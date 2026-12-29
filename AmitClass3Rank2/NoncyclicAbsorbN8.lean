/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbSetup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 1A: Theorem N8 for `(w_eff, mW) = (3, 3)` (`D ≅ C_p × C_p`, all `p ≥ 2`)

Closes all cases of `(w_eff, mW) = (3, 3)` with absorbable residual pairs where either:
1. `∃ χ ≠ 0, d(χ) ≤ 1` (which includes `h = 1`);
2. `h = 6`;
3. `h = 5` (`rank A = 1` and `rank A = 2` with the exact 10-parameter Jacobi family);
4. `h = 2` (with `∀ χ ≠ 0, d(χ) = 2`, including the irreducible quadratic `𝔽_{p²}` case).

Every case holds for all primes `p ≥ 2`, all arities `m ≥ 0`, and arbitrary `K = ker Γ`,
yielding `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

section FinrankHelpersN8

private theorem finrank_range_add_ker_n8 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_linearMap_eq_n8 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] :
    Module.finrank K (V →ₗ[K] W) = Module.finrank K V * Module.finrank K W := by
  let b := Module.finBasis K V
  let e : (V →ₗ[K] W) ≃ₗ[K] (Fin (Module.finrank K V) → W) :=
    { toFun := fun f i => f (b i)
      invFun := fun g => b.constr K g
      left_inv := fun f => b.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem finrank_sup_eq_add_of_disjoint_n8 {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A B : Submodule K V) (hd : Disjoint A B) :
    Module.finrank K (A ⊔ B : Submodule K V) = Module.finrank K A + Module.finrank K B := by
  let f : A × B →ₗ[K] (A ⊔ B : Submodule K V) :=
    { toFun := fun ab => ⟨ab.1.1 + ab.2.1, Submodule.add_mem_sup ab.1.2 ab.2.2⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
  have hbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have h0 : a.1 + b.1 = 0 := congrArg Subtype.val hab
      have ha_eq : a.1 = -b.1 := eq_neg_of_add_eq_zero_left h0
      have hmem : a.1 ∈ A ⊓ B := ⟨a.2, ha_eq ▸ B.neg_mem b.2⟩
      rw [hd.eq_bot] at hmem
      have ha0 : a.1 = 0 := (Submodule.mem_bot _).mp hmem
      have hb0 : b.1 = 0 := by rw [ha0, zero_add] at h0; exact h0
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    · rintro ⟨_, hv⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij), Module.finrank_prod]

private theorem finrank_map_eq_of_inj_n8 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (S : Submodule K V) :
    Module.finrank K (S.map f) = Module.finrank K S := by
  let g : S →ₗ[K] S.map f := (f.comp S.subtype).codRestrict (S.map f) fun s =>
    Submodule.mem_map_of_mem s.2
  have hbij : Function.Bijective g :=
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, ⟨s, hs, rfl⟩⟩ => ⟨⟨s, hs⟩, Subtype.ext rfl⟩⟩
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hbij)).symm

/-- For two nonzero linear forms on `𝔽_p²`, at least one of `(1, 0), (0, 1), (1, 1)` avoids
both kernels (all primes `p ≥ 2`). -/
private theorem exists_avoid_two_lines {p : ℕ} [Fact p.Prime]
    {a1 b1 a2 b2 : ZMod p} (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2 : a2 ≠ 0 ∨ b2 ≠ 0) :
    ∃ (u v : ZMod p), a1 * u + b1 * v ≠ 0 ∧ a2 * u + b2 * v ≠ 0 := by
  by_cases ha : a1 ≠ 0 ∧ a2 ≠ 0
  · exact ⟨1, 0, by simpa using ha.1, by simpa using ha.2⟩
  · by_cases hb : b1 ≠ 0 ∧ b2 ≠ 0
    · exact ⟨0, 1, by simpa using hb.1, by simpa using hb.2⟩
    · by_cases hab : a1 + b1 ≠ 0 ∧ a2 + b2 ≠ 0
      · exact ⟨1, 1, by simpa using hab.1, by simpa using hab.2⟩
      · exfalso
        push Not at ha hb hab
        by_cases h1a : a1 = 0
        · have h1b : b1 ≠ 0 := h1.resolve_left (not_not.mpr h1a)
          have h2b : b2 = 0 := hb h1b
          have h2a : a2 ≠ 0 := h2.resolve_right (not_not.mpr h2b)
          have hne1 : a1 + b1 ≠ 0 := by simpa [h1a] using h1b
          have hne2 : a2 + b2 ≠ 0 := by simpa [h2b] using h2a
          exact hne2 (hab hne1)
        · have h2a : a2 = 0 := ha h1a
          have h2b : b2 ≠ 0 := h2.resolve_left (not_not.mpr h2a)
          have h1b : b1 = 0 := by_contra fun h => h2b (hb h)
          have hne1 : a1 + b1 ≠ 0 := by simpa [h1b] using h1a
          have hne2 : a2 + b2 ≠ 0 := by simpa [h2a] using h2b
          exact hne2 (hab hne1)

end FinrankHelpersN8

/-! ### 1. Cases `∃ χ ≠ 0, d(χ) ≤ 1` (including `h = 1`) and `h = 6` -/

section N8Easy

/-- If some nonzero `χ ∈ (𝔽_p²)*` has `d(χ) ≤ 1`, then `alg` admits a `PartialSplit alg 1`. -/
theorem partialSplit_of_funcRank_le_one {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    (hχ : χ ≠ 0) (hd : alg.funcRank χ ≤ 1) :
    PartialSplit alg 1 := by
  let S₀ := alg.funcKer χ
  obtain ⟨T₀, hcompl'⟩ := Submodule.exists_isCompl S₀
  have hcompl : IsCompl T₀ S₀ := hcompl'.symm
  have hT_le : Module.finrank (ZMod p) T₀ ≤ 1 := by
    let Φ := (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
    have h1 := finrank_range_add_ker_n8 Φ
    have h2 : Module.finrank (ZMod p) T₀ + Module.finrank (ZMod p) S₀ =
        Module.finrank (ZMod p) V := by
      have h := finrank_sup_eq_add_of_disjoint_n8 T₀ S₀ hcompl.disjoint
      rw [hcompl.codisjoint.eq_top, finrank_top] at h
      exact h.symm
    change alg.funcRank χ + Module.finrank (ZMod p) S₀ = Module.finrank (ZMod p) V at h1
    omega
  refine ⟨T₀, S₀, hcompl, fun a ha b hb c _ => ?_,
    Or.inr (Or.inl ⟨rfl, χ, hχ, fun a ha b hb c _ =>
      alg.func_triple_funcKer_eq_zero χ ha hb c⟩)⟩
  have hβ0 : alg.β a b = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with h0 | h1
    · have hbot : T₀ = ⊥ := Submodule.finrank_eq_zero.mp h0
      have ha0 : a = 0 := (Submodule.mem_bot _).mp (hbot ▸ ha)
      rw [ha0, map_zero, LinearMap.zero_apply]
    · let bT := (Module.finBasis (ZMod p) T₀).reindex (finCongr h1)
      have ha' : a = (bT.repr ⟨a, ha⟩ 0) • (bT 0).1 := by
        simpa using congrArg Subtype.val (bT.sum_repr ⟨a, ha⟩).symm
      have hb' : b = (bT.repr ⟨b, hb⟩ 0) • (bT 0).1 := by
        simpa using congrArg Subtype.val (bT.sum_repr ⟨b, hb⟩).symm
      rw [ha', hb', map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self,
        smul_zero, smul_zero]
  rw [hβ0, map_zero]

/-- Case `h = 1`: every nonzero functional has `d(χ) ≤ 1`, giving `PartialSplit alg 1`. -/
theorem partialSplit_of_conjRank_one {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hh1 : alg.conjRank = 1) :
    PartialSplit alg 1 := by
  let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  have hχ : χ ≠ 0 := fun h0 => one_ne_zero (LinearMap.congr_fun h0 (1, 0))
  have hle : alg.funcRank χ ≤ 1 := by
    let ψ : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
      LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ
    have hrg : LinearMap.range (ψ.comp alg.Γ) = (LinearMap.range alg.Γ).map ψ := by
      ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
      exact ⟨fun ⟨v, hv⟩ => ⟨alg.Γ v, ⟨v, rfl⟩, hv⟩,
        fun ⟨_, ⟨v, rfl⟩, hv⟩ => ⟨v, hv⟩⟩
    change Module.finrank (ZMod p) (LinearMap.range (ψ.comp alg.Γ)) ≤ 1
    rw [hrg]
    have hle1 : Module.finrank (ZMod p) ((LinearMap.range alg.Γ).map ψ) ≤
        Module.finrank (ZMod p) (LinearMap.range alg.Γ) := by
      let g : LinearMap.range alg.Γ →ₗ[ZMod p] (LinearMap.range alg.Γ).map ψ :=
        { toFun := fun x => ⟨ψ x.1, Submodule.mem_map_of_mem x.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add ψ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul ψ _ _) }
      have hsurj : Function.Surjective g := fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext rfl⟩
      exact LinearMap.finrank_le_finrank_of_surjective hsurj
    exact hle1.trans hh1.le
  exact partialSplit_of_funcRank_le_one alg χ hχ hle

/-- Case `h = 6` (`dim W = 3`): `Γ(V) = Hom(W, 𝔽_p²)` gives a full bilinear 2-split (`c = 2`). -/
theorem partialSplit_of_conjRank_six {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh6 : alg.conjRank = 6) :
    PartialSplit alg 2 := by
  let K := alg.actionKer
  let χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  let χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  let K₁ := alg.funcKer χ₁
  let K₂ := alg.funcKer χ₂
  have hK₁_K₂ : K₁ ⊓ K₂ = K := by
    ext v; simp only [Submodule.mem_inf, K₁, K₂, alg.mem_funcKer_iff, K, AbsorbAlg.actionKer,
      LinearMap.mem_ker]
    exact ⟨fun ⟨h1, h2⟩ => LinearMap.ext fun w => Prod.ext (h1 w) (h2 w),
      fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have htop : LinearMap.range alg.Γ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    change alg.conjRank = Module.finrank (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))
    rw [hh6, finrank_linearMap_eq_n8, hW, Module.finrank_prod, Module.finrank_self])
  have hK₁_rk : alg.funcRank χ₁ = 3 := by
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₁).comp alg.Γ) := fun ℓ => by
      obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) (ℓ.prod 0)
      exact ⟨v, LinearMap.ext fun w => by change (alg.Γ v w).1 = ℓ w; rw [hv]; rfl⟩
    change Module.finrank (ZMod p) (LinearMap.range _) = 3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq_n8, hW,
      Module.finrank_self, mul_one]
  have hK₂_rk : alg.funcRank χ₂ = 3 := by
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₂).comp alg.Γ) := fun ℓ => by
      obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) ((0 : W →ₗ[ZMod p] ZMod p).prod ℓ)
      exact ⟨v, LinearMap.ext fun w => by change (alg.Γ v w).2 = ℓ w; rw [hv]; rfl⟩
    change Module.finrank (ZMod p) (LinearMap.range _) = 3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq_n8, hW,
      Module.finrank_self, mul_one]
  obtain ⟨T_sub, hT_compl⟩ := Submodule.exists_isCompl (K.comap K₂.subtype)
  let T₀ : Submodule (ZMod p) V := T_sub.map K₂.subtype
  have hdisj : Disjoint T₀ K₁ := by
    rw [Submodule.disjoint_def]
    intro v hvT hv1
    obtain ⟨⟨v', hv'⟩, hv_sub, rfl⟩ := Submodule.mem_map.mp hvT
    have hvK : v' ∈ K := hK₁_K₂ ▸ ⟨hv1, hv'⟩
    have hmem : (⟨v', hv'⟩ : K₂) ∈ K.comap K₂.subtype ⊓ T_sub := ⟨hvK, hv_sub⟩
    rw [hT_compl.disjoint.eq_bot] at hmem
    exact congrArg Subtype.val ((Submodule.mem_bot _).mp hmem)
  have hcodisj : Codisjoint T₀ K₁ := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    let X₂ : W →ₗ[ZMod p] (ZMod p × ZMod p) :=
      (0 : W →ₗ[ZMod p] ZMod p).prod (χ₂.comp (alg.Γ v))
    obtain ⟨v₁, hv₁⟩ := (LinearMap.range_eq_top.mp htop) X₂
    have hv₁_K₁ : v₁ ∈ K₁ := (alg.mem_funcKer_iff χ₁ v₁).mpr fun w => by
      change (alg.Γ v₁ w).1 = 0; rw [hv₁]; rfl
    have hv₂_K₂ : v - v₁ ∈ K₂ := (alg.mem_funcKer_iff χ₂ (v - v₁)).mpr fun w => by
      change (alg.Γ (v - v₁) w).2 = 0
      rw [map_sub, LinearMap.sub_apply, Prod.snd_sub, hv₁]
      exact sub_self _
    have hv₂_sup : (⟨v - v₁, hv₂_K₂⟩ : K₂) ∈ K.comap K₂.subtype ⊔ T_sub := by
      rw [hT_compl.codisjoint.eq_top]; trivial
    obtain ⟨⟨k, _⟩, hkK, ⟨t, _⟩, ht_sub, hkt⟩ := Submodule.mem_sup.mp hv₂_sup
    have hkt_val : k + t = v - v₁ := congrArg Subtype.val hkt
    have hv_eq : v = t + (k + v₁) := by
      calc v = (v - v₁) + v₁ := by abel
        _ = (k + t) + v₁ := by rw [← hkt_val]
        _ = t + (k + v₁) := by abel
    rw [hv_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ht_sub)
      (K₁.add_mem (hK₁_K₂ ▸ hkK).1 hv₁_K₁)
  refine ⟨T₀, K₁, ⟨hdisj, hcodisj⟩, fun a ha b hb c _ => ?_,
    Or.inr (Or.inr ⟨rfl, fun a ha b hb c _ => ?_⟩)⟩
  · obtain ⟨a', _, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := Submodule.mem_map.mp hb
    simp only [Submodule.coe_subtype]
    rw [alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ₂ (hK₂_rk.trans hW.symm) a'.2 b'.2, map_zero]
  · rw [alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ₁ (hK₁_rk.trans hW.symm) ha hb, map_zero]

end N8Easy

/-! ### 2. Case `h = 5` (`dim W = 3`, all `p ≥ 2`, arbitrary `K`) -/

section N8H5

/-- Helper for `h = 5`, `rank A = 1`: `range Γ = {X | χ₂(X w_*) = 0}` gives `PartialSplit alg 1`. -/
private theorem partialSplit_h5_rank1 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (bW : Module.Basis (Fin 3) (ZMod p) W) (a : Fin 6 → ZMod p)
    (hR5_eq_ker : ∀ x : Fin 6 → ZMod p,
      a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5 = 0 →
      ∃ v : V, (alg.Γ v (bW 0)).1 = x 0 ∧ (alg.Γ v (bW 1)).1 = x 1 ∧ (alg.Γ v (bW 2)).1 = x 2 ∧
        (alg.Γ v (bW 0)).2 = x 3 ∧ (alg.Γ v (bW 1)).2 = x 4 ∧ (alg.Γ v (bW 2)).2 = x 5)
    (ha_eq : ∀ v : V,
      a 0 * (alg.Γ v (bW 0)).1 + a 1 * (alg.Γ v (bW 1)).1 + a 2 * (alg.Γ v (bW 2)).1 +
      a 3 * (alg.Γ v (bW 0)).2 + a 4 * (alg.Γ v (bW 1)).2 + a 5 * (alg.Γ v (bW 2)).2 = 0)
    (r0 r1 s0 s1 s2 : ZMod p) (hr_ne : r0 ≠ 0 ∨ r1 ≠ 0)
    (ha0 : a 0 = r0 * s0) (ha1 : a 1 = r0 * s1) (ha2 : a 2 = r0 * s2)
    (ha3 : a 3 = r1 * s0) (ha4 : a 4 = r1 * s1) (ha5 : a 5 = r1 * s2) :
    PartialSplit alg 1 := by
  let K := alg.actionKer
  have hex_r' : ∃ r0' r1' : ZMod p, r0' * r1 - r1' * r0 = 1 := by
    rcases hr_ne with h | h
    · exact ⟨0, -r0⁻¹, by rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ h]⟩
    · exact ⟨r1⁻¹, 0, by rw [zero_mul, sub_zero, inv_mul_cancel₀ h]⟩
  obtain ⟨r0', r1', hrdet⟩ := hex_r'
  let χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => r0' * d.1 + r1' * d.2
      map_add' := fun _ _ => by simp; ring
      map_smul' := fun _ _ => by simp; ring }
  let χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => r0 * d.1 + r1 * d.2
      map_add' := fun _ _ => by simp; ring
      map_smul' := fun _ _ => by simp; ring }
  have hχ₂_ne : χ₂ ≠ 0 := fun h0 => by
    have h1 : r0 = 0 := by simpa [χ₂] using LinearMap.congr_fun h0 (1, 0)
    have h2 : r1 = 0 := by simpa [χ₂] using LinearMap.congr_fun h0 (0, 1)
    exact hr_ne.elim (fun h => h h1) (fun h => h h2)
  let K₁ := alg.funcKer χ₁
  let K₂ := alg.funcKer χ₂
  have hK₁_K₂ : K₁ ⊓ K₂ = K := by
    ext v; simp only [Submodule.mem_inf, K₁, K₂, alg.mem_funcKer_iff, K, AbsorbAlg.actionKer,
      LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      apply LinearMap.ext; intro w
      have h1w : r0' * (alg.Γ v w).1 + r1' * (alg.Γ v w).2 = 0 := h1 w
      have h2w : r0 * (alg.Γ v w).1 + r1 * (alg.Γ v w).2 = 0 := h2 w
      apply Prod.ext
      · calc (alg.Γ v w).1 = (alg.Γ v w).1 * (r0' * r1 - r1' * r0) := by rw [hrdet, mul_one]
          _ = r1 * (r0' * (alg.Γ v w).1 + r1' * (alg.Γ v w).2) -
                r1' * (r0 * (alg.Γ v w).1 + r1 * (alg.Γ v w).2) := by ring
          _ = 0 := by rw [h1w, h2w]; ring
      · calc (alg.Γ v w).2 = (alg.Γ v w).2 * (r0' * r1 - r1' * r0) := by rw [hrdet, mul_one]
          _ = r0' * (r0 * (alg.Γ v w).1 + r1 * (alg.Γ v w).2) -
                r0 * (r0' * (alg.Γ v w).1 + r1' * (alg.Γ v w).2) := by ring
          _ = 0 := by rw [h1w, h2w]; ring
    · intro h; rw [h]; exact ⟨fun _ => by simp, fun _ => by simp⟩
  -- `χ₁ ∘ Γ : V →ₗ W*` is surjective (`funcRank χ₁ = 3`), so `β(K₁, K₁) = 0`.
  have hK₁_rk : alg.funcRank χ₁ = 3 := by
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₁).comp alg.Γ) := fun ℓ => by
      let c0 := ℓ (bW 0); let c1 := ℓ (bW 1); let c2 := ℓ (bW 2)
      let x : Fin 6 → ZMod p := ![r1 * c0, r1 * c1, r1 * c2, -r0 * c0, -r0 * c1, -r0 * c2]
      have horth : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5 = 0 := by
        change a 0 * (r1 * c0) + a 1 * (r1 * c1) + a 2 * (r1 * c2) +
          a 3 * (-r0 * c0) + a 4 * (-r0 * c1) + a 5 * (-r0 * c2) = 0
        rw [ha0, ha1, ha2, ha3, ha4, ha5]; ring
      obtain ⟨v, h0, h1, h2, h3, h4, h5⟩ := hR5_eq_ker x horth
      change (alg.Γ v (bW 0)).1 = r1 * c0 at h0
      change (alg.Γ v (bW 1)).1 = r1 * c1 at h1
      change (alg.Γ v (bW 2)).1 = r1 * c2 at h2
      change (alg.Γ v (bW 0)).2 = -r0 * c0 at h3
      change (alg.Γ v (bW 1)).2 = -r0 * c1 at h4
      change (alg.Γ v (bW 2)).2 = -r0 * c2 at h5
      refine ⟨v, bW.ext fun i => ?_⟩
      fin_cases i
      · change r0' * (alg.Γ v (bW 0)).1 + r1' * (alg.Γ v (bW 0)).2 = c0
        rw [h0, h3]
        calc r0' * (r1 * c0) + r1' * (-r0 * c0) = c0 * (r0' * r1 - r1' * r0) := by ring
          _ = c0 := by rw [hrdet, mul_one]
      · change r0' * (alg.Γ v (bW 1)).1 + r1' * (alg.Γ v (bW 1)).2 = c1
        rw [h1, h4]
        calc r0' * (r1 * c1) + r1' * (-r0 * c1) = c1 * (r0' * r1 - r1' * r0) := by ring
          _ = c1 := by rw [hrdet, mul_one]
      · change r0' * (alg.Γ v (bW 2)).1 + r1' * (alg.Γ v (bW 2)).2 = c2
        rw [h2, h5]
        calc r0' * (r1 * c2) + r1' * (-r0 * c2) = c2 * (r0' * r1 - r1' * r0) := by ring
          _ = c2 := by rw [hrdet, mul_one]
    change Module.finrank (ZMod p) (LinearMap.range _) = 3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq_n8, hW,
      Module.finrank_self, mul_one]
  -- Pick complement `T₀` of `K` inside `K₁` and set `S₀ = K₂`.
  obtain ⟨T_sub, hT_compl⟩ := Submodule.exists_isCompl (K.comap K₁.subtype)
  let T₀ : Submodule (ZMod p) V := T_sub.map K₁.subtype
  have hdisj : Disjoint T₀ K₂ := by
    rw [Submodule.disjoint_def]
    intro v hvT hv2
    obtain ⟨⟨v', hv'⟩, hv_sub, rfl⟩ := Submodule.mem_map.mp hvT
    have hvK : v' ∈ K := hK₁_K₂ ▸ ⟨hv', hv2⟩
    have hmem : (⟨v', hv'⟩ : K₁) ∈ K.comap K₁.subtype ⊓ T_sub := ⟨hvK, hv_sub⟩
    rw [hT_compl.disjoint.eq_bot] at hmem
    exact congrArg Subtype.val ((Submodule.mem_bot _).mp hmem)
  have hcodisj : Codisjoint T₀ K₂ := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    let d0 := χ₂ (alg.Γ v (bW 0))
    let d1 := χ₂ (alg.Γ v (bW 1))
    let d2 := χ₂ (alg.Γ v (bW 2))
    let x : Fin 6 → ZMod p := ![-r1' * d0, -r1' * d1, -r1' * d2, r0' * d0, r0' * d1, r0' * d2]
    have hsd : s0 * d0 + s1 * d1 + s2 * d2 = 0 := by
      have hv := ha_eq v
      rw [ha0, ha1, ha2, ha3, ha4, ha5] at hv
      dsimp only [d0, d1, d2, χ₂, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination hv
    have horth : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5 = 0 := by
      change a 0 * (-r1' * d0) + a 1 * (-r1' * d1) + a 2 * (-r1' * d2) +
        a 3 * (r0' * d0) + a 4 * (r0' * d1) + a 5 * (r0' * d2) = 0
      rw [ha0, ha1, ha2, ha3, ha4, ha5]
      calc _ = (r0' * r1 - r1' * r0) * (s0 * d0 + s1 * d1 + s2 * d2) := by ring
        _ = 0 := by rw [hsd, mul_zero]
    obtain ⟨v₁, h0, h1, h2, h3, h4, h5⟩ := hR5_eq_ker x horth
    change (alg.Γ v₁ (bW 0)).1 = -r1' * d0 at h0
    change (alg.Γ v₁ (bW 1)).1 = -r1' * d1 at h1
    change (alg.Γ v₁ (bW 2)).1 = -r1' * d2 at h2
    change (alg.Γ v₁ (bW 0)).2 = r0' * d0 at h3
    change (alg.Γ v₁ (bW 1)).2 = r0' * d1 at h4
    change (alg.Γ v₁ (bW 2)).2 = r0' * d2 at h5
    have hv₁_K₁ : v₁ ∈ K₁ := (alg.mem_funcKer_iff χ₁ v₁).mpr fun w => by
      have hw := (bW.sum_repr w).symm; rw [Fin.sum_univ_three] at hw
      rw [hw]; simp only [map_add, map_smul, smul_eq_mul]
      have c0 : χ₁ (alg.Γ v₁ (bW 0)) = 0 := by
        change r0' * (alg.Γ v₁ (bW 0)).1 + r1' * (alg.Γ v₁ (bW 0)).2 = 0
        rw [h0, h3]; ring
      have c1 : χ₁ (alg.Γ v₁ (bW 1)) = 0 := by
        change r0' * (alg.Γ v₁ (bW 1)).1 + r1' * (alg.Γ v₁ (bW 1)).2 = 0
        rw [h1, h4]; ring
      have c2 : χ₁ (alg.Γ v₁ (bW 2)) = 0 := by
        change r0' * (alg.Γ v₁ (bW 2)).1 + r1' * (alg.Γ v₁ (bW 2)).2 = 0
        rw [h2, h5]; ring
      rw [c0, c1, c2]; ring
    have hv₂_K₂ : v - v₁ ∈ K₂ := (alg.mem_funcKer_iff χ₂ (v - v₁)).mpr fun w => by
      have hw := (bW.sum_repr w).symm; rw [Fin.sum_univ_three] at hw
      rw [hw]; simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul]
      have c0 : χ₂ (alg.Γ v₁ (bW 0)) = d0 := by
        change r0 * (alg.Γ v₁ (bW 0)).1 + r1 * (alg.Γ v₁ (bW 0)).2 = d0
        rw [h0, h3]
        calc _ = d0 * (r0' * r1 - r1' * r0) := by ring
          _ = d0 := by rw [hrdet, mul_one]
      have c1 : χ₂ (alg.Γ v₁ (bW 1)) = d1 := by
        change r0 * (alg.Γ v₁ (bW 1)).1 + r1 * (alg.Γ v₁ (bW 1)).2 = d1
        rw [h1, h4]
        calc _ = d1 * (r0' * r1 - r1' * r0) := by ring
          _ = d1 := by rw [hrdet, mul_one]
      have c2 : χ₂ (alg.Γ v₁ (bW 2)) = d2 := by
        change r0 * (alg.Γ v₁ (bW 2)).1 + r1 * (alg.Γ v₁ (bW 2)).2 = d2
        rw [h2, h5]
        calc _ = d2 * (r0' * r1 - r1' * r0) := by ring
          _ = d2 := by rw [hrdet, mul_one]
      rw [c0, c1, c2]; dsimp only [d0, d1, d2]; ring
    have hv₁_sup : (⟨v₁, hv₁_K₁⟩ : K₁) ∈ K.comap K₁.subtype ⊔ T_sub := by
      rw [hT_compl.codisjoint.eq_top]; trivial
    obtain ⟨⟨k, _⟩, hkK, ⟨t, _⟩, ht_sub, hkt⟩ := Submodule.mem_sup.mp hv₁_sup
    have hkt_val : k + t = v₁ := congrArg Subtype.val hkt
    have hv_eq : v = t + (k + (v - v₁)) := by
      calc v = v₁ + (v - v₁) := by abel
        _ = (k + t) + (v - v₁) := by rw [← hkt_val]
        _ = t + (k + (v - v₁)) := by abel
    rw [hv_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ht_sub)
      (K₂.add_mem (hK₁_K₂ ▸ hkK).2 hv₂_K₂)
  refine ⟨T₀, K₂, ⟨hdisj, hcodisj⟩, fun a ha b hb c _ => ?_,
    Or.inr (Or.inl ⟨rfl, χ₂, hχ₂_ne, fun a ha b hb c _ =>
      alg.func_triple_funcKer_eq_zero χ₂ ha hb c⟩)⟩
  obtain ⟨a', _, rfl⟩ := Submodule.mem_map.mp ha
  obtain ⟨b', _, rfl⟩ := Submodule.mem_map.mp hb
  simp only [Submodule.coe_subtype]
  rw [alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ₁ (hK₁_rk.trans hW.symm) a'.2 b'.2, map_zero]

/-- Helper for `h = 5`, `rank A = 2` (in normalized `sl₂ + column` coordinates):
existence of a nonzero solution `(x, y, z)` to `P_z(x, y, z) = 0` with `(x, y) ≠ (0, 0)`. -/
private theorem exists_Pz_zero_xy_ne {p : ℕ} [Fact p.Prime]
    (a4 a5 a6 a7 a8 a9 : ZMod p) (hne : a7 ≠ 0 ∨ a8 ≠ 0 ∨ a9 ≠ 0) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧
      a5 * x ^ 2 - 2 * a6 * x * y - a4 * y ^ 2 + 2 * z * (-a7 * x + a8 * y) - a9 * z ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    by_cases h5 : a5 = 0
    · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [h5]⟩
    · by_cases h4 : a4 = 0
      · exact ⟨0, 1, 0, Or.inr one_ne_zero, by simp [h4]⟩
      · refine ⟨1, 1, 0, Or.inl one_ne_zero, ?_⟩
        have ha5 : a5 = 1 := by fin_cases a5 <;> tauto
        have ha4 : a4 = 1 := by fin_cases a4 <;> tauto
        have h2z : (2 : ZMod 2) = 0 := rfl
        rw [ha5, ha4]; simp [h2z]
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    by_cases h9 : a9 = 0
    · have h78 : a7 ≠ 0 ∨ a8 ≠ 0 := hne.imp_right fun h => h.resolve_right (not_not.mpr h9)
      rcases h78 with h7 | h8
      · let c := -a7
        have hc : c ≠ 0 := neg_ne_zero.mpr h7
        let z := -(a5) * (2 * c)⁻¹
        refine ⟨1, 0, z, Or.inl one_ne_zero, ?_⟩
        rw [h9]
        have h2c : 2 * c ≠ 0 := mul_ne_zero h2ne hc
        calc a5 * 1 ^ 2 - 2 * a6 * 1 * 0 - a4 * 0 ^ 2 + 2 * z * (-a7 * 1 + a8 * 0) - 0 * z ^ 2
            = a5 + (-a5) * ((2 * c)⁻¹ * (2 * c)) := by dsimp only [z, c]; ring
          _ = 0 := by rw [inv_mul_cancel₀ h2c]; ring
      · let z := a4 * (2 * a8)⁻¹
        refine ⟨0, 1, z, Or.inr one_ne_zero, ?_⟩
        rw [h9]
        have h2c : 2 * a8 ≠ 0 := mul_ne_zero h2ne h8
        calc a5 * 0 ^ 2 - 2 * a6 * 0 * 1 - a4 * 1 ^ 2 + 2 * z * (-a7 * 0 + a8 * 1) - 0 * z ^ 2
            = -a4 + a4 * ((2 * a8)⁻¹ * (2 * a8)) := by dsimp only [z]; ring
          _ = 0 := by rw [inv_mul_cancel₀ h2c]; ring
    · -- `a9 ≠ 0`, odd `p ≥ 3`: Warning on 1 quadratic in 3 vars gives `≥ p ≥ 3 > 1` zeros.
      let U := Fin 3 → ZMod p
      let qf : Multiplicative U → ZMod p := fun u =>
        let v := toAdd u
        a5 * v 0 ^ 2 - 2 * a6 * v 0 * v 1 - a4 * v 1 ^ 2 +
          2 * v 2 * (-a7 * v 0 + a8 * v 1) - a9 * v 2 ^ 2
      have hpoly : IsPolyMap p 2 qf := by
        let p0 : U →ₗ[ZMod p] ZMod p := LinearMap.proj 0
        let p1 : U →ₗ[ZMod p] ZMod p := LinearMap.proj 1
        let p2 : U →ₗ[ZMod p] ZMod p := LinearMap.proj 2
        let m : ZMod p →ₗ[ZMod p] ZMod p →ₗ[ZMod p] ZMod p := LinearMap.mul (ZMod p) (ZMod p)
        have h00 := (IsPolyMap.const a5).mul (isPolyMap_bilinear m p0 p0)
        have h01 := (IsPolyMap.const (-2 * a6)).mul (isPolyMap_bilinear m p0 p1)
        have h11 := (IsPolyMap.const (-a4)).mul (isPolyMap_bilinear m p1 p1)
        have h20 := (IsPolyMap.const (-2 * a7)).mul (isPolyMap_bilinear m p2 p0)
        have h21 := (IsPolyMap.const (2 * a8)).mul (isPolyMap_bilinear m p2 p1)
        have h22 := (IsPolyMap.const (-a9)).mul (isPolyMap_bilinear m p2 p2)
        have hall := ((((h00.add h01).add h11).add h20).add h21).add h22
        convert hall using 1
        funext u
        change a5 * toAdd u 0 ^ 2 - 2 * a6 * toAdd u 0 * toAdd u 1 - a4 * toAdd u 1 ^ 2 +
          2 * toAdd u 2 * (-a7 * toAdd u 0 + a8 * toAdd u 1) - a9 * toAdd u 2 ^ 2 =
          a5 * (toAdd u 0 * toAdd u 0) + -2 * a6 * (toAdd u 0 * toAdd u 1) +
            -a4 * (toAdd u 1 * toAdd u 1) + -2 * a7 * (toAdd u 2 * toAdd u 0) +
            2 * a8 * (toAdd u 2 * toAdd u 1) + -a9 * (toAdd u 2 * toAdd u 2)
        ring
      let f : Unit → Multiplicative U → ZMod p := fun _ u => qf u
      have hwarn := card_zeros_system_ge (p := p) (isPGroup_multiplicative_zmod (p := p) (U := U))
        (f := f) (k := fun _ => 2) (fun _ => hpoly) (1 : Multiplicative U)
        (fun _ => by
          change a5 * (0 : ZMod p) ^ 2 - 2 * a6 * 0 * 0 - a4 * 0 ^ 2 +
            2 * 0 * (-a7 * 0 + a8 * 0) - a9 * 0 ^ 2 = 0
          ring)
      have hcardU : Nat.card (Multiplicative U) = p ^ 3 := by
        rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hsumk : (∑ _ : Unit, (2 : ℕ)) = 2 := by simp
      rw [hcardU, hsumk] at hwarn
      have hgt1 : 1 < Nat.card {u : Multiplicative U // ∀ j : Unit, f j u = 0} := by
        have hge : p ≤ Nat.card {u : Multiplicative U // ∀ j : Unit, f j u = 0} := by
          have h1 : p ^ 2 * p ≤ p ^ 2 * Nat.card {u : Multiplicative U // ∀ j : Unit, f j u = 0} :=
            by simpa [pow_succ] using hwarn
          exact Nat.le_of_mul_le_mul_left h1 (pow_pos hp.pos 2)
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        omega
      have hex_ne : ∃ u : Multiplicative U, qf u = 0 ∧ toAdd u ≠ 0 := by
        by_contra hall; push Not at hall
        have hle1 : Nat.card {u : Multiplicative U // ∀ j : Unit, f j u = 0} ≤ 1 := by
          have hinj : Function.Injective
              (fun _ : {u : Multiplicative U // ∀ j : Unit, f j u = 0} => ()) := fun a b _ => by
            apply Subtype.ext; apply toAdd.injective
            rw [hall a.1 (a.2 ()), hall b.1 (b.2 ())]
          exact (Nat.card_le_card_of_injective _ hinj).trans (by simp)
        omega
      obtain ⟨u, hu0, hune⟩ := hex_ne
      let v := toAdd u
      have hxy : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0; push Not at h0
        have hv2 : v 2 ≠ 0 := fun h2 => hune (funext fun i => by fin_cases i <;> tauto)
        have hq0 : -a9 * v 2 ^ 2 = 0 := by simpa [qf, v, h0.1, h0.2] using hu0
        have hsq0 : v 2 ^ 2 = 0 := (mul_eq_zero.mp hq0).resolve_left (neg_ne_zero.mpr h9)
        exact hv2 (mul_self_eq_zero.mp (by rwa [← sq]))
      exact ⟨v 0, v 1, v 2, hxy, hu0⟩

/-- Internal normalized data for `h = 5`, `rank A = 2` (10-parameter Jacobi table). -/
private structure H5Rank2Data (p : ℕ) [Fact p.Prime] (V W : Type*)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] where
  alg : AbsorbAlg p V W
  hW : Module.finrank (ZMod p) W = 3
  hh5 : alg.conjRank = 5
  A_lin : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p)
  hA_inj : Function.Injective A_lin
  u₀ : W
  u₁ : W
  u₂ : W
  μ₀ : W →ₗ[ZMod p] ZMod p
  μ₁ : W →ₗ[ZMod p] ZMod p
  μ₂ : W →ₗ[ZMod p] ZMod p
  hw_dec : ∀ w : W, w = μ₀ w • u₀ + μ₁ w • u₁ + μ₂ w • u₂
  hμ_u0 : μ₀ u₀ = 1 ∧ μ₁ u₀ = 0 ∧ μ₂ u₀ = 0
  hμ_u1 : μ₀ u₁ = 0 ∧ μ₁ u₁ = 1 ∧ μ₂ u₁ = 0
  hμ_u2 : μ₀ u₂ = 0 ∧ μ₁ u₂ = 0 ∧ μ₂ u₂ = 1
  e₀ : V
  e₁ : V
  e₂ : V
  e₃ : V
  e₄ : V
  he0 : ∀ w : W, A_lin (alg.Γ e₀ w) = (μ₀ w, -μ₁ w)
  he1 : ∀ w : W, A_lin (alg.Γ e₁ w) = (μ₁ w, 0)
  he2 : ∀ w : W, A_lin (alg.Γ e₂ w) = (0, μ₀ w)
  he3 : ∀ w : W, A_lin (alg.Γ e₃ w) = (μ₂ w, 0)
  he4 : ∀ w : W, A_lin (alg.Γ e₄ w) = (0, μ₂ w)
  hind : ∀ x0 x1 x2 x3 x4 : ZMod p,
    x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄ ∈ alg.actionKer →
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0
  hE5_mem : ∀ v : V, v ∈ Submodule.span (ZMod p) ({e₀, e₁, e₂, e₃, e₄} : Set V) ↔
    ∃ x0 x1 x2 x3 x4 : ZMod p, x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄ = v
  hE5_compl : IsCompl (Submodule.span (ZMod p) ({e₀, e₁, e₂, e₃, e₄} : Set V)) alg.actionKer
  hVK : ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u = 0
  a0 : ZMod p
  a1 : ZMod p
  a2 : ZMod p
  a3 : ZMod p
  a4 : ZMod p
  a5 : ZMod p
  a6 : ZMod p
  a7 : ZMod p
  a8 : ZMod p
  a9 : ZMod p
  hb01 : alg.β e₀ e₁ = a3 • u₀ + a0 • u₁ + a4 • u₂
  hb02 : alg.β e₀ e₂ = a1 • u₀ + a2 • u₁ + (-a5) • u₂
  hb12 : alg.β e₁ e₂ = a2 • u₀ + a3 • u₁ + (-a6) • u₂
  hb13 : alg.β e₁ e₃ = 0
  hb24 : alg.β e₂ e₄ = 0
  hb23 : alg.β e₂ e₃ = a5 • u₀ + a6 • u₁ + (-a7) • u₂
  hb03 : alg.β e₀ e₃ = (-a6) • u₀ + a4 • u₁ + a8 • u₂
  hb14 : alg.β e₁ e₄ = (-a6) • u₀ + a4 • u₁ + a8 • u₂
  hb04 : alg.β e₀ e₄ = (-a5) • u₀ + (-a6) • u₁ + a7 • u₂
  hb34 : alg.β e₃ e₄ = a7 • u₀ + a8 • u₁ + a9 • u₂
  mkChi : ZMod p → ZMod p → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p
  hchi_ne : ∀ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) → mkChi α β ≠ 0
  hchi_eval : ∀ (α β x0 x1 x2 x3 x4 : ZMod p) (w : W),
    mkChi α β (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄) w) =
    (α * x0 + β * x2) * μ₀ w + (α * x1 - β * x0) * μ₁ w + (α * x3 + β * x4) * μ₂ w

/-- Subcase 1 (`a7 = a8 = a9 = 0`) of `h = 5`, `rank A = 2`. -/
private theorem partialSplit_h5_rank2_subcase1 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (ha7 : D.a7 = 0) (ha8 : D.a8 = 0) (ha9 : D.a9 = 0) :
    PartialSplit D.alg 1 := by
  let K := D.alg.actionKer
  let Ψ : (Fin 3 → ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun c =>
        (c 0 * D.a2 - c 1 * D.a1 + c 2 * D.a3, c 0 * D.a3 - c 1 * D.a2 + c 2 * D.a0)
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp <;> ring }
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker Ψ) := by
    have h1 := finrank_range_add_ker_n8 Ψ
    have h2 : Module.finrank (ZMod p) (LinearMap.range Ψ) ≤ 2 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_prod, Module.finrank_self])
    have h3 : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
    omega
  have hex_c : ∃ c : Fin 3 → ZMod p, c ≠ 0 ∧ Ψ c = 0 := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.ker Ψ = ⊥ := eq_bot_iff.mpr fun c hc => by
      by_contra hne; exact hall c hne (LinearMap.mem_ker.mp hc)
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ne, hc0⟩ := hex_c
  have hc0_1 : c 0 * D.a2 - c 1 * D.a1 + c 2 * D.a3 = 0 := congrArg Prod.fst hc0
  have hc0_2 : c 0 * D.a3 - c 1 * D.a2 + c 2 * D.a0 = 0 := congrArg Prod.snd hc0
  have hex_αβ : ∃ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) ∧
      c 0 * (α * β) + c 1 * (β ^ 2) - c 2 * (α ^ 2) ≠ 0 := by
    by_cases h2 : c 2 ≠ 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using neg_ne_zero.mpr h2⟩
    · by_cases h1 : c 1 ≠ 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by simpa using h1⟩
      · push Not at h2 h1
        have h0 : c 0 ≠ 0 := fun h0 => hc_ne (funext fun i => by fin_cases i <;> tauto)
        exact ⟨1, 1, Or.inl one_ne_zero, by simpa [h1, h2] using h0⟩
  obtain ⟨α, β, hαβ_ne, hval_ne⟩ := hex_αβ
  let vχ : V := (α * β) • D.e₀ + (β ^ 2) • D.e₁ + (-(α ^ 2)) • D.e₂
  let T₀ : Submodule (ZMod p) V :=
    { carrier := {v | ∃ x0 x1 x2 : ZMod p,
        c 0 * x0 + c 1 * x1 + c 2 * x2 = 0 ∧ v = x0 • D.e₀ + x1 • D.e₁ + x2 • D.e₂}
      add_mem' := by
        rintro _ _ ⟨x0, x1, x2, hx, rfl⟩ ⟨y0, y1, y2, hy, rfl⟩
        exact ⟨x0 + y0, x1 + y1, x2 + y2, by linear_combination hx + hy, by
          simp only [add_smul]; abel⟩
      zero_mem' := ⟨0, 0, 0, by ring, by simp⟩
      smul_mem' := by
        rintro r _ ⟨x0, x1, x2, hx, rfl⟩
        exact ⟨r * x0, r * x1, r * x2, by linear_combination r * hx, by
          simp only [mul_smul, smul_add]⟩ }
  let S₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {vχ, D.e₃, D.e₄} ⊔ K
  have hcompl : IsCompl T₀ S₀ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvT hvS
      obtain ⟨x0, x1, x2, hcx, rfl⟩ := hvT
      obtain ⟨s, hs, k, hk, heq⟩ := Submodule.mem_sup.mp hvS
      rw [Submodule.mem_span_insert] at hs; obtain ⟨t, s', hs', rfl⟩ := hs
      rw [Submodule.mem_span_pair] at hs'; obtain ⟨x3, x4, rfl⟩ := hs'
      have hm : (x0 - t * (α * β)) • D.e₀ + (x1 - t * β ^ 2) • D.e₁ + (x2 + t * α ^ 2) • D.e₂ +
          (-x3) • D.e₃ + (-x4) • D.e₄ ∈ K := by
        have h1 : (x0 - t * (α * β)) • D.e₀ + (x1 - t * β ^ 2) • D.e₁ + (x2 + t * α ^ 2) • D.e₂ +
            (-x3) • D.e₃ + (-x4) • D.e₄ = k := by
          have h' : x0 • D.e₀ + x1 • D.e₁ + x2 • D.e₂ =
              (t • ((α * β) • D.e₀ + (β ^ 2) • D.e₁ + (-(α ^ 2)) • D.e₂) +
                (x3 • D.e₃ + x4 • D.e₄)) + k := heq.symm
          simp only [smul_add, smul_neg, smul_smul, sub_smul, add_smul, neg_smul] at h' ⊢
          calc _ = (x0 • D.e₀ + x1 • D.e₁ + x2 • D.e₂) -
                ((t * (α * β)) • D.e₀ + (t * β ^ 2) • D.e₁ + -((t * α ^ 2) • D.e₂) +
                  (x3 • D.e₃ + x4 • D.e₄)) := by abel
            _ = k := by rw [h']; abel
        rw [h1]; exact hk
      obtain ⟨h0, h1, h2, _, _⟩ := D.hind _ _ _ _ _ hm
      have hx0 : x0 = t * (α * β) := sub_eq_zero.mp h0
      have hx1 : x1 = t * β ^ 2 := sub_eq_zero.mp h1
      have hx2 : x2 = -(t * α ^ 2) := eq_neg_of_add_eq_zero_left h2
      have ht0 : t * (c 0 * (α * β) + c 1 * β ^ 2 - c 2 * α ^ 2) = 0 := by
        linear_combination hcx - c 0 * hx0 - c 1 * hx1 - c 2 * hx2
      have ht : t = 0 := (mul_eq_zero.mp ht0).resolve_right hval_ne
      rw [ht, zero_mul] at hx0 hx1 hx2; rw [neg_zero] at hx2
      rw [hx0, hx1, hx2]; simp
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v ∈ Submodule.span (ZMod p) ({D.e₀, D.e₁, D.e₂, D.e₃, D.e₄} : Set V) ⊔ K := by
        rw [D.hE5_compl.codisjoint.eq_top]; trivial
      obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := (D.hE5_mem e).mp he
      let t := (c 0 * x0 + c 1 * x1 + c 2 * x2) *
        (c 0 * (α * β) + c 1 * β ^ 2 - c 2 * α ^ 2)⁻¹
      have hct : c 0 * (x0 - t * (α * β)) + c 1 * (x1 - t * β ^ 2) +
          c 2 * (x2 + t * α ^ 2) = 0 := by
        calc _ = (c 0 * x0 + c 1 * x1 + c 2 * x2) -
              (c 0 * x0 + c 1 * x1 + c 2 * x2) *
                ((c 0 * (α * β) + c 1 * β ^ 2 - c 2 * α ^ 2)⁻¹ *
                  (c 0 * (α * β) + c 1 * β ^ 2 - c 2 * α ^ 2)) := by dsimp only [t]; ring
          _ = 0 := by rw [inv_mul_cancel₀ hval_ne]; ring
      have hv_eq : (x0 • D.e₀ + x1 • D.e₁ + x2 • D.e₂ + x3 • D.e₃ + x4 • D.e₄) + k =
          ((x0 - t * (α * β)) • D.e₀ + (x1 - t * β ^ 2) • D.e₁ + (x2 + t * α ^ 2) • D.e₂) +
          ((t • vχ + (x3 • D.e₃ + x4 • D.e₄)) + k) := by
        dsimp only [vχ]
        simp only [sub_smul, add_smul, smul_add, smul_neg, smul_smul, neg_smul]; abel
      rw [hv_eq]
      exact Submodule.add_mem_sup ⟨_, _, _, hct, rfl⟩
        (Submodule.add_mem_sup
          (Submodule.mem_span_insert.mpr ⟨t, _,
            Submodule.mem_span_pair.mpr ⟨x3, x4, rfl⟩, rfl⟩) hk)
  refine ⟨T₀, S₀, hcompl, fun a ha b hb d hd => ?_,
    Or.inr (Or.inl ⟨rfl, D.mkChi α β, D.hchi_ne α β hαβ_ne, fun a ha b hb d hd => ?_⟩)⟩
  · obtain ⟨xa0, xa1, xa2, hca, rfl⟩ := ha
    obtain ⟨xb0, xb1, xb2, hcb, rfl⟩ := hb
    obtain ⟨xd0, xd1, xd2, _, rfl⟩ := hd
    have hβab : D.alg.β (xa0 • D.e₀ + xa1 • D.e₁ + xa2 • D.e₂)
        (xb0 • D.e₀ + xb1 • D.e₁ + xb2 • D.e₂) =
        (xa1 * xb2 - xa2 * xb1) • D.alg.β D.e₁ D.e₂ +
        (xa2 * xb0 - xa0 * xb2) • D.alg.β D.e₂ D.e₀ +
        (xa0 * xb1 - xa1 * xb0) • D.alg.β D.e₀ D.e₁ := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
        smul_zero, add_zero, zero_add]
      rw [D.alg.β_skew D.e₁ D.e₀, D.alg.β_skew D.e₀ D.e₂, D.alg.β_skew D.e₂ D.e₁]
      simp only [smul_add, smul_neg, sub_smul, smul_smul]
      simp only [mul_comm (xb0), mul_comm (xb1), mul_comm (xb2)]
      abel
    have hμ01 : D.μ₀ (D.alg.β (xa0 • D.e₀ + xa1 • D.e₁ + xa2 • D.e₂)
          (xb0 • D.e₀ + xb1 • D.e₁ + xb2 • D.e₂)) = 0 ∧
        D.μ₁ (D.alg.β (xa0 • D.e₀ + xa1 • D.e₁ + xa2 • D.e₂)
          (xb0 • D.e₀ + xb1 • D.e₁ + xb2 • D.e₂)) = 0 := by
      rw [hβab, D.alg.β_skew D.e₂ D.e₀, D.hb12, D.hb02, D.hb01]
      have hcross : ∃ t0 : ZMod p,
          xa1 * xb2 - xa2 * xb1 = t0 * c 0 ∧
          xa2 * xb0 - xa0 * xb2 = t0 * c 1 ∧
          xa0 * xb1 - xa1 * xb0 = t0 * c 2 := by
        have hex : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
          by_contra h0; push Not at h0
          exact hc_ne (funext fun i => by fin_cases i <;> tauto)
        rcases hex with h0 | h1 | h2
        · refine ⟨(xa1 * xb2 - xa2 * xb1) * (c 0)⁻¹,
            by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one], ?_, ?_⟩
          · apply mul_right_cancel₀ h0
            calc (xa2 * xb0 - xa0 * xb2) * c 0
                = xa2 * (c 0 * xb0) - xb2 * (c 0 * xa0) := by ring
              _ = xa2 * (-(c 1 * xb1 + c 2 * xb2)) - xb2 * (-(c 1 * xa1 + c 2 * xa2)) := by
                    rw [show c 0 * xb0 = -(c 1 * xb1 + c 2 * xb2) by linear_combination hcb,
                      show c 0 * xa0 = -(c 1 * xa1 + c 2 * xa2) by linear_combination hca]
              _ = (xa1 * xb2 - xa2 * xb1) * c 1 := by ring
              _ = (xa1 * xb2 - xa2 * xb1) * (c 0)⁻¹ * c 1 * c 0 := by
                    rw [mul_comm _ (c 0), ← mul_assoc (c 0), mul_comm (c 0),
                      mul_assoc _ (c 0)⁻¹, inv_mul_cancel₀ h0, mul_one]
          · apply mul_right_cancel₀ h0
            calc (xa0 * xb1 - xa1 * xb0) * c 0
                = xb1 * (c 0 * xa0) - xa1 * (c 0 * xb0) := by ring
              _ = xb1 * (-(c 1 * xa1 + c 2 * xa2)) - xa1 * (-(c 1 * xb1 + c 2 * xb2)) := by
                    rw [show c 0 * xb0 = -(c 1 * xb1 + c 2 * xb2) by linear_combination hcb,
                      show c 0 * xa0 = -(c 1 * xa1 + c 2 * xa2) by linear_combination hca]
              _ = (xa1 * xb2 - xa2 * xb1) * c 2 := by ring
              _ = (xa1 * xb2 - xa2 * xb1) * (c 0)⁻¹ * c 2 * c 0 := by
                    rw [mul_comm _ (c 0), ← mul_assoc (c 0), mul_comm (c 0),
                      mul_assoc _ (c 0)⁻¹, inv_mul_cancel₀ h0, mul_one]
        · refine ⟨(xa2 * xb0 - xa0 * xb2) * (c 1)⁻¹, ?_,
            by rw [mul_assoc, inv_mul_cancel₀ h1, mul_one], ?_⟩
          · apply mul_right_cancel₀ h1
            calc (xa1 * xb2 - xa2 * xb1) * c 1
                = xb2 * (c 1 * xa1) - xa2 * (c 1 * xb1) := by ring
              _ = xb2 * (-(c 0 * xa0 + c 2 * xa2)) - xa2 * (-(c 0 * xb0 + c 2 * xb2)) := by
                    rw [show c 1 * xb1 = -(c 0 * xb0 + c 2 * xb2) by linear_combination hcb,
                      show c 1 * xa1 = -(c 0 * xa0 + c 2 * xa2) by linear_combination hca]
              _ = (xa2 * xb0 - xa0 * xb2) * c 0 := by ring
              _ = (xa2 * xb0 - xa0 * xb2) * (c 1)⁻¹ * c 0 * c 1 := by
                    rw [mul_comm _ (c 1), ← mul_assoc (c 1), mul_comm (c 1),
                      mul_assoc _ (c 1)⁻¹, inv_mul_cancel₀ h1, mul_one]
          · apply mul_right_cancel₀ h1
            calc (xa0 * xb1 - xa1 * xb0) * c 1
                = xa0 * (c 1 * xb1) - xb0 * (c 1 * xa1) := by ring
              _ = xa0 * (-(c 0 * xb0 + c 2 * xb2)) - xb0 * (-(c 0 * xa0 + c 2 * xa2)) := by
                    rw [show c 1 * xb1 = -(c 0 * xb0 + c 2 * xb2) by linear_combination hcb,
                      show c 1 * xa1 = -(c 0 * xa0 + c 2 * xa2) by linear_combination hca]
              _ = (xa2 * xb0 - xa0 * xb2) * c 2 := by ring
              _ = (xa2 * xb0 - xa0 * xb2) * (c 1)⁻¹ * c 2 * c 1 := by
                    rw [mul_comm _ (c 1), ← mul_assoc (c 1), mul_comm (c 1),
                      mul_assoc _ (c 1)⁻¹, inv_mul_cancel₀ h1, mul_one]
        · refine ⟨(xa0 * xb1 - xa1 * xb0) * (c 2)⁻¹, ?_, ?_,
            by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]⟩
          · apply mul_right_cancel₀ h2
            calc (xa1 * xb2 - xa2 * xb1) * c 2
                = xa1 * (c 2 * xb2) - xb1 * (c 2 * xa2) := by ring
              _ = xa1 * (-(c 0 * xb0 + c 1 * xb1)) - xb1 * (-(c 0 * xa0 + c 1 * xa1)) := by
                    rw [show c 2 * xb2 = -(c 0 * xb0 + c 1 * xb1) by linear_combination hcb,
                      show c 2 * xa2 = -(c 0 * xa0 + c 1 * xa1) by linear_combination hca]
              _ = (xa0 * xb1 - xa1 * xb0) * c 0 := by ring
              _ = (xa0 * xb1 - xa1 * xb0) * (c 2)⁻¹ * c 0 * c 2 := by
                    rw [mul_comm _ (c 2), ← mul_assoc (c 2), mul_comm (c 2),
                      mul_assoc _ (c 2)⁻¹, inv_mul_cancel₀ h2, mul_one]
          · apply mul_right_cancel₀ h2
            calc (xa2 * xb0 - xa0 * xb2) * c 2
                = xb0 * (c 2 * xa2) - xa0 * (c 2 * xb2) := by ring
              _ = xb0 * (-(c 0 * xa0 + c 1 * xa1)) - xa0 * (-(c 0 * xb0 + c 1 * xb1)) := by
                    rw [show c 2 * xb2 = -(c 0 * xb0 + c 1 * xb1) by linear_combination hcb,
                      show c 2 * xa2 = -(c 0 * xa0 + c 1 * xa1) by linear_combination hca]
              _ = (xa0 * xb1 - xa1 * xb0) * c 1 := by ring
              _ = (xa0 * xb1 - xa1 * xb0) * (c 2)⁻¹ * c 1 * c 2 := by
                    rw [mul_comm _ (c 2), ← mul_assoc (c 2), mul_comm (c 2),
                      mul_assoc _ (c 2)⁻¹, inv_mul_cancel₀ h2, mul_one]
      obtain ⟨t0, ht0, ht1, ht2⟩ := hcross
      constructor
      · simp only [map_add, map_smul, map_neg, smul_eq_mul, D.hμ_u0, D.hμ_u1, D.hμ_u2,
          ht0, ht1, ht2]
        linear_combination t0 * hc0_1
      · simp only [map_add, map_smul, map_neg, smul_eq_mul, D.hμ_u0, D.hμ_u1, D.hμ_u2,
          ht0, ht1, ht2]
        linear_combination t0 * hc0_2
    apply D.hA_inj; rw [map_zero]
    rw [map_add D.alg.Γ, LinearMap.add_apply, map_add D.alg.Γ, LinearMap.add_apply,
      map_smul D.alg.Γ, LinearMap.smul_apply, map_smul D.alg.Γ, LinearMap.smul_apply,
      map_smul D.alg.Γ, LinearMap.smul_apply, map_add D.A_lin, map_add D.A_lin,
      map_smul D.A_lin, map_smul D.A_lin, map_smul D.A_lin,
      D.he0, D.he1, D.he2, hμ01.1, hμ01.2]
    simp
  · obtain ⟨sa, hsa, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨sb, hsb, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨sd, hsd, kd, hkd, rfl⟩ := Submodule.mem_sup.mp hd
    rw [Submodule.mem_span_insert] at hsa hsb hsd
    obtain ⟨ta, sa', hsa', rfl⟩ := hsa
    obtain ⟨tb, sb', hsb', rfl⟩ := hsb
    obtain ⟨td, sd', hsd', rfl⟩ := hsd
    rw [Submodule.mem_span_pair] at hsa' hsb' hsd'
    obtain ⟨a3', a4', rfl⟩ := hsa'
    obtain ⟨b3', b4', rfl⟩ := hsb'
    obtain ⟨d3', d4', rfl⟩ := hsd'
    have hμ2_0 : D.μ₂ (D.alg.β (ta • vχ + (a3' • D.e₃ + a4' • D.e₄) + ka)
        (tb • vχ + (b3' • D.e₃ + b4' • D.e₄) + kb)) = 0 := by
      have hve3 : D.μ₂ (D.alg.β vχ D.e₃) = 0 := by
        dsimp only [vχ]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          D.hb03, D.hb13, D.hb23, ha7, ha8, D.hμ_u0, D.hμ_u1, D.hμ_u2, smul_eq_mul, map_zero]
        ring
      have hve4 : D.μ₂ (D.alg.β vχ D.e₄) = 0 := by
        dsimp only [vχ]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          D.hb04, D.hb14, D.hb24, ha7, ha8, D.hμ_u0, D.hμ_u1, D.hμ_u2, smul_eq_mul, map_zero]
        ring
      have he34 : D.alg.β D.e₃ D.e₄ = 0 := by rw [D.hb34, ha7, ha8, ha9]; simp
      have hka_l : ∀ v, D.alg.β ka v = 0 := fun v => by
        rw [D.alg.β_skew, D.hVK v ka hka, neg_zero]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        D.hVK _ kb hkb, hka_l, D.alg.β_self, he34, D.alg.β_skew D.e₄ D.e₃,
        D.alg.β_skew D.e₃ vχ, D.alg.β_skew D.e₄ vχ, map_neg, hve3, hve4,
        map_zero, neg_zero, smul_zero, add_zero]
    have hχd : ∀ w : W, D.mkChi α β (D.alg.Γ (td • vχ + (d3' • D.e₃ + d4' • D.e₄) + kd) w) =
        (α * d3' + β * d4') * D.μ₂ w := fun w => by
      rw [map_add D.alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hkd, LinearMap.zero_apply,
        add_zero]
      have heq : td • vχ + (d3' • D.e₃ + d4' • D.e₄) =
          (td * (α * β)) • D.e₀ + (td * β ^ 2) • D.e₁ + (-(td * α ^ 2)) • D.e₂ +
          d3' • D.e₃ + d4' • D.e₄ := by
        dsimp only [vχ]; simp only [smul_add, smul_neg, smul_smul, neg_smul]; abel
      rw [heq, D.hchi_eval]; ring
    rw [hχd, hμ2_0, mul_zero]

/-- Tiny coordinate helpers for `β(u, e_j)` in `H5Rank2Data` (avoids heartbeat blowups). -/
private theorem h5_β_u_e0 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (u0 u1 u2 u3 u4 : ZMod p) :
    let u := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
    D.μ₀ (D.alg.β u D.e₀) = -D.a3 * u1 - D.a1 * u2 + D.a6 * u3 + D.a5 * u4 ∧
    D.μ₁ (D.alg.β u D.e₀) = -D.a0 * u1 - D.a2 * u2 - D.a4 * u3 + D.a6 * u4 ∧
    D.μ₂ (D.alg.β u D.e₀) = -D.a4 * u1 + D.a5 * u2 - D.a8 * u3 - D.a7 * u4 := by
  intro u; dsimp only [u]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
      D.alg.β_skew D.e₁ D.e₀, D.alg.β_skew D.e₂ D.e₀, D.alg.β_skew D.e₃ D.e₀,
      D.alg.β_skew D.e₄ D.e₀, D.hb01, D.hb02, D.hb03, D.hb04,
      D.hμ_u0, D.hμ_u1, D.hμ_u2, map_zero, map_neg, smul_eq_mul]
    ring

private theorem h5_β_u_e1 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (u0 u1 u2 u3 u4 : ZMod p) :
    let u := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
    D.μ₀ (D.alg.β u D.e₁) = D.a3 * u0 - D.a2 * u2 + D.a6 * u4 ∧
    D.μ₁ (D.alg.β u D.e₁) = D.a0 * u0 - D.a3 * u2 - D.a4 * u4 ∧
    D.μ₂ (D.alg.β u D.e₁) = D.a4 * u0 + D.a6 * u2 - D.a8 * u4 := by
  intro u; dsimp only [u]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
      D.alg.β_skew D.e₂ D.e₁, D.alg.β_skew D.e₃ D.e₁, D.alg.β_skew D.e₄ D.e₁,
      D.hb01, D.hb12, D.hb13, D.hb14,
      D.hμ_u0, D.hμ_u1, D.hμ_u2, map_zero, map_neg, smul_eq_mul]
    ring

private theorem h5_β_u_e2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (u0 u1 u2 u3 u4 : ZMod p) :
    let u := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
    D.μ₀ (D.alg.β u D.e₂) = D.a1 * u0 + D.a2 * u1 - D.a5 * u3 ∧
    D.μ₁ (D.alg.β u D.e₂) = D.a2 * u0 + D.a3 * u1 - D.a6 * u3 ∧
    D.μ₂ (D.alg.β u D.e₂) = -D.a5 * u0 - D.a6 * u1 + D.a7 * u3 := by
  intro u; dsimp only [u]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
      D.alg.β_skew D.e₃ D.e₂, D.alg.β_skew D.e₄ D.e₂,
      D.hb02, D.hb12, D.hb23, D.hb24,
      D.hμ_u0, D.hμ_u1, D.hμ_u2, map_zero, map_neg, smul_eq_mul]
    ring

private theorem h5_β_u_e3 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (u0 u1 u2 u3 u4 : ZMod p) :
    let u := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
    D.μ₀ (D.alg.β u D.e₃) = -D.a6 * u0 + D.a5 * u2 - D.a7 * u4 ∧
    D.μ₁ (D.alg.β u D.e₃) = D.a4 * u0 + D.a6 * u2 - D.a8 * u4 ∧
    D.μ₂ (D.alg.β u D.e₃) = D.a8 * u0 - D.a7 * u2 - D.a9 * u4 := by
  intro u; dsimp only [u]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
      D.alg.β_skew D.e₄ D.e₃, D.hb03, D.hb13, D.hb23, D.hb34,
      D.hμ_u0, D.hμ_u1, D.hμ_u2, map_zero, map_neg, smul_eq_mul]
    ring

private theorem h5_β_u_e4 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (u0 u1 u2 u3 u4 : ZMod p) :
    let u := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
    D.μ₀ (D.alg.β u D.e₄) = -D.a5 * u0 - D.a6 * u1 + D.a7 * u3 ∧
    D.μ₁ (D.alg.β u D.e₄) = -D.a6 * u0 + D.a4 * u1 + D.a8 * u3 ∧
    D.μ₂ (D.alg.β u D.e₄) = D.a7 * u0 + D.a8 * u1 + D.a9 * u3 := by
  intro u; dsimp only [u]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, D.alg.β_self,
      D.hb04, D.hb14, D.hb24, D.hb34,
      D.hμ_u0, D.hμ_u1, D.hμ_u2, map_zero, smul_eq_mul]
    ring

/-- Subcase 2 (`(a7, a8, a9) ≠ 0`) of `h = 5`, `rank A = 2`. -/
private theorem partialSplit_h5_rank2_subcase2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (D : H5Rank2Data p V W) (h789 : D.a7 ≠ 0 ∨ D.a8 ≠ 0 ∨ D.a9 ≠ 0) :
    PartialSplit D.alg 1 := by
  let K := D.alg.actionKer
  obtain ⟨x, y, z, hxy_ne, hPz0⟩ :=
    exists_Pz_zero_xy_ne D.a4 D.a5 D.a6 D.a7 D.a8 D.a9 h789
  let Px : ZMod p := D.a1 * x ^ 2 - 2 * D.a2 * x * y + D.a3 * y ^ 2 +
    2 * z * (-D.a5 * x + D.a6 * y) + D.a7 * z ^ 2
  let Py : ZMod p := -D.a2 * x ^ 2 + 2 * D.a3 * x * y - D.a0 * y ^ 2 +
    2 * z * (D.a6 * x + D.a4 * y) - D.a8 * z ^ 2
  have hex_αβ : ∃ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) ∧ -α * Px + β * Py = 0 := by
    by_cases hPy : Py ≠ 0
    · exact ⟨Py, Px, Or.inl hPy, by ring⟩
    · push Not at hPy; exact ⟨0, 1, Or.inr one_ne_zero, by simp [hPy]⟩
  obtain ⟨α, β, hαβ_ne, hPxy0⟩ := hex_αβ
  have h1_ne : -β ≠ 0 ∨ α ≠ 0 :=
    hαβ_ne.elim (fun h => Or.inr h) (fun h => Or.inl (neg_ne_zero.mpr h))
  have h2_ne : y ≠ 0 ∨ x ≠ 0 := hxy_ne.symm
  obtain ⟨α', β', hΔ_ne', hxy'_ne⟩ := exists_avoid_two_lines h1_ne h2_ne
  have hΔ_ne : α * β' - β * α' ≠ 0 := by
    have : α * β' - β * α' = -β * α' + α * β' := by ring
    rw [this]; exact hΔ_ne'
  let χ := D.mkChi α β
  let χ' := D.mkChi α' β'
  have hχ_ne : χ ≠ 0 := D.hchi_ne α β hαβ_ne
  have hex_u : ∃ u0 u1 u2 u3 u4 : ZMod p,
      α * u0 + β * u2 = x ∧ α * u1 - β * u0 = -y ∧ α * u3 + β * u4 = z := by
    by_cases hα : α ≠ 0
    · refine ⟨α⁻¹ * x, α⁻¹ * (-y + β * (α⁻¹ * x)), 0, α⁻¹ * z, 0, ?_, ?_, ?_⟩
      · rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
      · rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]; ring
      · rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    · push Not at hα
      have hβ : β ≠ 0 := hαβ_ne.resolve_left (not_not.mpr hα)
      refine ⟨β⁻¹ * y, 0, β⁻¹ * x, 0, β⁻¹ * z, ?_, ?_, ?_⟩
      · rw [hα, zero_mul, zero_add, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
      · rw [hα, zero_mul, zero_sub, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
      · rw [hα, zero_mul, zero_add, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  obtain ⟨u0, u1, u2, u3, u4, hu_x, hu_y, hu_z⟩ := hex_u
  let u : V := u0 • D.e₀ + u1 • D.e₁ + u2 • D.e₂ + u3 • D.e₃ + u4 • D.e₄
  let wχ : V := β • D.e₃ + (-α) • D.e₄
  let vχ : V := (α * β) • D.e₀ + (β ^ 2) • D.e₁ + (-(α ^ 2)) • D.e₂
  let wχ' : V := β' • D.e₃ + (-α') • D.e₄
  let vχ' : V := (α' * β') • D.e₀ + (β' ^ 2) • D.e₁ + (-(α' ^ 2)) • D.e₂
  have hχ_u : ∀ w : W, χ (D.alg.Γ u w) = x * D.μ₀ w - y * D.μ₁ w + z * D.μ₂ w := fun w => by
    dsimp only [χ, u]; rw [D.hchi_eval, hu_x, hu_y, hu_z]; ring
  have hwχ_mem : wχ ∈ D.alg.funcKer χ := (D.alg.mem_funcKer_iff χ wχ).mpr fun w => by
    have heq : wχ = (0 : ZMod p) • D.e₀ + (0 : ZMod p) • D.e₁ + (0 : ZMod p) • D.e₂ +
        β • D.e₃ + (-α) • D.e₄ := by dsimp only [wχ]; simp
    rw [heq]; dsimp only [χ]; rw [D.hchi_eval]; ring
  have hvχ_mem : vχ ∈ D.alg.funcKer χ := (D.alg.mem_funcKer_iff χ vχ).mpr fun w => by
    have heq : vχ = (α * β) • D.e₀ + (β ^ 2) • D.e₁ + (-(α ^ 2)) • D.e₂ +
        (0 : ZMod p) • D.e₃ + (0 : ZMod p) • D.e₄ := by dsimp only [vχ]; simp
    rw [heq]; dsimp only [χ]; rw [D.hchi_eval]; ring
  have hwχ'_mem : wχ' ∈ D.alg.funcKer χ' := (D.alg.mem_funcKer_iff χ' wχ').mpr fun w => by
    have heq : wχ' = (0 : ZMod p) • D.e₀ + (0 : ZMod p) • D.e₁ + (0 : ZMod p) • D.e₂ +
        β' • D.e₃ + (-α') • D.e₄ := by dsimp only [wχ']; simp
    rw [heq]; dsimp only [χ']; rw [D.hchi_eval]; ring
  have hvχ'_mem : vχ' ∈ D.alg.funcKer χ' := (D.alg.mem_funcKer_iff χ' vχ').mpr fun w => by
    have heq : vχ' = (α' * β') • D.e₀ + (β' ^ 2) • D.e₁ + (-(α' ^ 2)) • D.e₂ +
        (0 : ZMod p) • D.e₃ + (0 : ZMod p) • D.e₄ := by dsimp only [vχ']; simp
    rw [heq]; dsimp only [χ']; rw [D.hchi_eval]; ring
  have hχ_rk : ∀ (γ δ : ZMod p), (γ ≠ 0 ∨ δ ≠ 0) → D.alg.funcRank (D.mkChi γ δ) = 3 := by
    intro γ δ hγδ
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) (D.mkChi γ δ)).comp D.alg.Γ) := by
      intro ℓ
      let l0 := ℓ D.u₀; let l1 := ℓ D.u₁; let l2 := ℓ D.u₂
      by_cases hγ : γ ≠ 0
      · let v : V := (γ⁻¹ * l0) • D.e₀ + (γ⁻¹ * (l1 + δ * (γ⁻¹ * l0))) • D.e₁ +
          (0 : ZMod p) • D.e₂ + (γ⁻¹ * l2) • D.e₃ + (0 : ZMod p) • D.e₄
        refine ⟨v, LinearMap.ext fun w => ?_⟩
        change D.mkChi γ δ (D.alg.Γ v w) = ℓ w
        dsimp only [v]; rw [D.hchi_eval]
        have h1 : γ * (γ⁻¹ * l0) + δ * 0 = l0 := by
          rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
        have h2 : γ * (γ⁻¹ * (l1 + δ * (γ⁻¹ * l0))) - δ * (γ⁻¹ * l0) = l1 := by
          rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul]; ring
        have h3 : γ * (γ⁻¹ * l2) + δ * 0 = l2 := by
          rw [mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
        rw [h1, h2, h3]
        conv_rhs => rw [D.hw_dec w]
        simp only [map_add, map_smul, smul_eq_mul, l0, l1, l2]; ring
      · push Not at hγ
        have hδ : δ ≠ 0 := hγδ.resolve_left (not_not.mpr hγ)
        let v : V := (-(δ⁻¹ * l1)) • D.e₀ + (0 : ZMod p) • D.e₁ + (δ⁻¹ * l0) • D.e₂ +
          (0 : ZMod p) • D.e₃ + (δ⁻¹ * l2) • D.e₄
        refine ⟨v, LinearMap.ext fun w => ?_⟩
        change D.mkChi γ δ (D.alg.Γ v w) = ℓ w
        dsimp only [v]; rw [D.hchi_eval, hγ]
        have h1 : 0 * -(δ⁻¹ * l1) + δ * (δ⁻¹ * l0) = l0 := by
          rw [zero_mul, zero_add, ← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
        have h2 : 0 * 0 - δ * -(δ⁻¹ * l1) = l1 := by
          rw [mul_zero, zero_sub, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
        have h3 : 0 * 0 + δ * (δ⁻¹ * l2) = l2 := by
          rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
        rw [h1, h2, h3]
        conv_rhs => rw [D.hw_dec w]
        simp only [map_add, map_smul, smul_eq_mul, l0, l1, l2]; ring
    change Module.finrank (ZMod p) (LinearMap.range _) = 3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq_n8, D.hW,
      Module.finrank_self, mul_one]
  have hχ'_ne : α' ≠ 0 ∨ β' ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2, mul_zero, mul_zero, sub_self] at hΔ_ne
    exact hΔ_ne rfl
  have hKχ_eq : D.alg.funcKer χ = Submodule.span (ZMod p) {wχ, vχ} ⊔ K := by
    have hle : Submodule.span (ZMod p) {wχ, vχ} ⊔ K ≤ D.alg.funcKer χ := by
      refine sup_le ?_ fun k hk => (D.alg.mem_funcKer_iff χ k).mpr fun w => by
        rw [LinearMap.mem_ker.mp hk, LinearMap.zero_apply, map_zero]
      rw [Submodule.span_le]; rintro v (rfl | rfl) <;> assumption
    have hker_dim : Module.finrank (ZMod p) (D.alg.funcKer χ) = 2 + Module.finrank (ZMod p) K := by
      let Φ := (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp D.alg.Γ
      have h1 := finrank_range_add_ker_n8 Φ
      have h2 := finrank_range_add_ker_n8 D.alg.Γ
      have h3 := hχ_rk α β hαβ_ne
      change D.alg.funcRank χ + Module.finrank (ZMod p) (D.alg.funcKer χ) =
        Module.finrank (ZMod p) V at h1
      change D.alg.conjRank + Module.finrank (ZMod p) K = Module.finrank (ZMod p) V at h2
      rw [h3] at h1; rw [D.hh5] at h2; omega
    have hind2 : ∀ c1 c2 : ZMod p, c1 • wχ + c2 • vχ ∈ K → c1 = 0 ∧ c2 = 0 := by
      intro c1 c2 hm
      have heq : c1 • wχ + c2 • vχ =
          (c2 * (α * β)) • D.e₀ + (c2 * β ^ 2) • D.e₁ + (-(c2 * α ^ 2)) • D.e₂ +
          (c1 * β) • D.e₃ + (-(c1 * α)) • D.e₄ := by
        dsimp only [wχ, vχ]
        simp only [smul_add, smul_neg, smul_smul, neg_smul]; abel
      rw [heq] at hm
      obtain ⟨_, h1, h2, h3, h4⟩ := D.hind _ _ _ _ _ hm
      rcases hαβ_ne with hα | hβ
      · have hc1 : c1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h4)).resolve_right hα
        have hc2 : c2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right (pow_ne_zero 2 hα)
        exact ⟨hc1, hc2⟩
      · have hc1 : c1 = 0 := (mul_eq_zero.mp h3).resolve_right hβ
        have hc2 : c2 = 0 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hβ)
        exact ⟨hc1, hc2⟩
    have hdisj2 : Disjoint (Submodule.span (ZMod p) ({wχ, vχ} : Set V)) K := by
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      rw [Submodule.mem_span_pair] at hv1; obtain ⟨c1, c2, rfl⟩ := hv1
      obtain ⟨rfl, rfl⟩ := hind2 c1 c2 hv2; simp
    have hdim2 : 2 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) ({wχ, vχ} : Set V)) := by
      let g : (Fin 2 → ZMod p) →ₗ[ZMod p] Submodule.span (ZMod p) ({wχ, vχ} : Set V) :=
        { toFun := fun q => ⟨q 0 • wχ + q 1 • vχ, Submodule.mem_span_pair.mpr ⟨q 0, q 1, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (by
            change (a 0 + b 0) • wχ + (a 1 + b 1) • vχ = (a 0 • wχ + a 1 • vχ) +
              (b 0 • wχ + b 1 • vχ)
            simp only [add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by
            change (r * a 0) • wχ + (r * a 1) • vχ = r • (a 0 • wχ + a 1 • vχ)
            simp only [mul_smul, smul_add]) }
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        have h0 : q 0 • wχ + q 1 • vχ = 0 := congrArg Subtype.val hq
        have hm : q 0 • wχ + q 1 • vχ ∈ K := by rw [h0]; exact K.zero_mem
        obtain ⟨h0', h1'⟩ := hind2 (q 0) (q 1) hm
        funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hg_inj
    have hsup2 := finrank_sup_eq_add_of_disjoint_n8 _ K hdisj2
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (by omega))).symm
  -- Evaluate `χ(Γ u (β u wχ)) = P_z = 0` and `χ(Γ u (β u vχ)) = -α P_x + β P_y = 0`.
  have hχ_uw : χ (D.alg.Γ u (D.alg.β u wχ)) = 0 := by
    rw [hχ_u]
    obtain ⟨he3_0, he3_1, he3_2⟩ := h5_β_u_e3 D u0 u1 u2 u3 u4
    obtain ⟨he4_0, he4_1, he4_2⟩ := h5_β_u_e4 D u0 u1 u2 u3 u4
    have hμ0 : D.μ₀ (D.alg.β u wχ) = β * (-D.a6 * u0 + D.a5 * u2 - D.a7 * u4) +
        (-α) * (-D.a5 * u0 - D.a6 * u1 + D.a7 * u3) := by
      dsimp only [wχ]; rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, he3_0, he4_0]
    have hμ1 : D.μ₁ (D.alg.β u wχ) = β * (D.a4 * u0 + D.a6 * u2 - D.a8 * u4) +
        (-α) * (-D.a6 * u0 + D.a4 * u1 + D.a8 * u3) := by
      dsimp only [wχ]; rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, he3_1, he4_1]
    have hμ2 : D.μ₂ (D.alg.β u wχ) = β * (D.a8 * u0 - D.a7 * u2 - D.a9 * u4) +
        (-α) * (D.a7 * u0 + D.a8 * u1 + D.a9 * u3) := by
      dsimp only [wχ]; rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, he3_2, he4_2]
    rw [hμ0, hμ1, hμ2]
    have hy' : y = β * u0 - α * u1 := by linear_combination hu_y
    calc _ = D.a5 * (α * u0 + β * u2) ^ 2 + 2 * D.a6 * (α * u0 + β * u2) * (α * u1 - β * u0) -
            D.a4 * (α * u1 - β * u0) ^ 2 +
            2 * (α * u3 + β * u4) * (-D.a7 * (α * u0 + β * u2) - D.a8 * (α * u1 - β * u0)) -
            D.a9 * (α * u3 + β * u4) ^ 2 := by
              rw [← hu_x, hy', ← hu_z]; ring
      _ = D.a5 * x ^ 2 - 2 * D.a6 * x * y - D.a4 * y ^ 2 +
            2 * z * (-D.a7 * x + D.a8 * y) - D.a9 * z ^ 2 := by
              rw [hu_x, hu_y, hu_z]; ring
      _ = 0 := hPz0
  have hχ_uv : χ (D.alg.Γ u (D.alg.β u vχ)) = 0 := by
    rw [hχ_u]
    obtain ⟨he0_0, he0_1, he0_2⟩ := h5_β_u_e0 D u0 u1 u2 u3 u4
    obtain ⟨he1_0, he1_1, he1_2⟩ := h5_β_u_e1 D u0 u1 u2 u3 u4
    obtain ⟨he2_0, he2_1, he2_2⟩ := h5_β_u_e2 D u0 u1 u2 u3 u4
    have hμ0 : D.μ₀ (D.alg.β u vχ) = (α * β) * (-D.a3 * u1 - D.a1 * u2 + D.a6 * u3 + D.a5 * u4) +
        β ^ 2 * (D.a3 * u0 - D.a2 * u2 + D.a6 * u4) +
        (-(α ^ 2)) * (D.a1 * u0 + D.a2 * u1 - D.a5 * u3) := by
      dsimp only [vχ]
      simp only [map_add, map_smul, smul_eq_mul]
      dsimp only [u]; rw [he0_0, he1_0, he2_0]
    have hμ1 : D.μ₁ (D.alg.β u vχ) = (α * β) * (-D.a0 * u1 - D.a2 * u2 - D.a4 * u3 + D.a6 * u4) +
        β ^ 2 * (D.a0 * u0 - D.a3 * u2 - D.a4 * u4) +
        (-(α ^ 2)) * (D.a2 * u0 + D.a3 * u1 - D.a6 * u3) := by
      dsimp only [vχ]
      simp only [map_add, map_smul, smul_eq_mul]
      dsimp only [u]; rw [he0_1, he1_1, he2_1]
    have hμ2 : D.μ₂ (D.alg.β u vχ) = (α * β) * (-D.a4 * u1 + D.a5 * u2 - D.a8 * u3 - D.a7 * u4) +
        β ^ 2 * (D.a4 * u0 + D.a6 * u2 - D.a8 * u4) +
        (-(α ^ 2)) * (-D.a5 * u0 - D.a6 * u1 + D.a7 * u3) := by
      dsimp only [vχ]
      simp only [map_add, map_smul, smul_eq_mul]
      dsimp only [u]; rw [he0_2, he1_2, he2_2]
    rw [hμ0, hμ1, hμ2]
    have hy' : y = β * u0 - α * u1 := by linear_combination hu_y
    calc _ = -α * (D.a1 * (α * u0 + β * u2) ^ 2 +
              2 * D.a2 * (α * u0 + β * u2) * (α * u1 - β * u0) +
              D.a3 * (α * u1 - β * u0) ^ 2 +
              2 * (α * u3 + β * u4) * (-D.a5 * (α * u0 + β * u2) - D.a6 * (α * u1 - β * u0)) +
              D.a7 * (α * u3 + β * u4) ^ 2) +
            β * (-D.a2 * (α * u0 + β * u2) ^ 2 -
              2 * D.a3 * (α * u0 + β * u2) * (α * u1 - β * u0) -
              D.a0 * (α * u1 - β * u0) ^ 2 +
              2 * (α * u3 + β * u4) * (D.a6 * (α * u0 + β * u2) - D.a4 * (α * u1 - β * u0)) -
              D.a8 * (α * u3 + β * u4) ^ 2) := by
                rw [← hu_x, hy', ← hu_z]; ring
      _ = -α * Px + β * Py := by rw [hu_x, hu_y, hu_z]; dsimp only [Px, Py]; ring
      _ = 0 := hPxy0
  -- Set `T₀ = span{wχ', vχ'}` and `S₀ = K_χ ⊔ span{u}`.
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {wχ', vχ'}
  let S₀ : Submodule (ZMod p) V := D.alg.funcKer χ ⊔ Submodule.span (ZMod p) {u}
  have hdisj_TS : Disjoint T₀ S₀ := by
    rw [Submodule.disjoint_def]
    intro v hvT hvS
    rw [Submodule.mem_span_pair] at hvT; obtain ⟨c1, c2, rfl⟩ := hvT
    obtain ⟨k, hk, su, hsu, heq⟩ := Submodule.mem_sup.mp hvS
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hsu
    have hχeq : ∀ w : W, χ (D.alg.Γ (c1 • wχ' + c2 • vχ') w) = t * χ (D.alg.Γ u w) := fun w => by
      rw [← heq, map_add D.alg.Γ, LinearMap.add_apply, map_add χ,
        (D.alg.mem_funcKer_iff χ k).mp hk w, zero_add, map_smul D.alg.Γ, LinearMap.smul_apply,
        map_smul χ, smul_eq_mul]
    have hχT : ∀ w : W, χ (D.alg.Γ (c1 • wχ' + c2 • vχ') w) =
        (c2 * (α * β' - β * α') * α') * D.μ₀ w +
        (c2 * (α * β' - β * α') * β') * D.μ₁ w +
        (c1 * (α * β' - β * α')) * D.μ₂ w := fun w => by
      have h1 : c1 • wχ' + c2 • vχ' = (c2 * (α' * β')) • D.e₀ + (c2 * β' ^ 2) • D.e₁ +
          (-(c2 * α' ^ 2)) • D.e₂ + (c1 * β') • D.e₃ + (-(c1 * α')) • D.e₄ := by
        dsimp only [wχ', vχ']
        simp only [smul_add, smul_neg, smul_smul, neg_smul]; abel
      rw [h1]; dsimp only [χ]; rw [D.hchi_eval]; ring
    have he0' := hχeq D.u₀; rw [hχT, hχ_u] at he0'; simp only [D.hμ_u0] at he0'
    have he1' := hχeq D.u₁; rw [hχT, hχ_u] at he1'; simp only [D.hμ_u1] at he1'
    have he2' := hχeq D.u₂; rw [hχT, hχ_u] at he2'; simp only [D.hμ_u2] at he2'
    have hc2_0 : c2 * (α * β' - β * α') * (y * α' + x * β') = 0 := by
      linear_combination y * he0' + x * he1'
    have hc2 : c2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hc2_0).resolve_right
      hxy'_ne)).resolve_right hΔ_ne
    have ht : t = 0 := by
      rw [hc2] at he0' he1'
      have hx0 : t * x = 0 := by linear_combination -he0'
      have hy0 : t * y = 0 := by linear_combination he1'
      exact hxy_ne.elim (fun hx => (mul_eq_zero.mp hx0).resolve_right hx)
        (fun hy => (mul_eq_zero.mp hy0).resolve_right hy)
    have hc1 : c1 = 0 := by
      rw [ht] at he2'
      have : c1 * (α * β' - β * α') = 0 := by linear_combination he2'
      exact (mul_eq_zero.mp this).resolve_right hΔ_ne
    rw [hc1, hc2]; simp
  have hcodisj_TS : Codisjoint T₀ S₀ := by
    have hdimT : 2 ≤ Module.finrank (ZMod p) T₀ := by
      let g : (Fin 2 → ZMod p) →ₗ[ZMod p] T₀ :=
        { toFun := fun q => ⟨q 0 • wχ' + q 1 • vχ', Submodule.mem_span_pair.mpr ⟨q 0, q 1, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (by
            change (a 0 + b 0) • wχ' + (a 1 + b 1) • vχ' =
              (a 0 • wχ' + a 1 • vχ') + (b 0 • wχ' + b 1 • vχ')
            simp only [add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by
            change (r * a 0) • wχ' + (r * a 1) • vχ' = r • (a 0 • wχ' + a 1 • vχ')
            simp only [mul_smul, smul_add]) }
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        have h0 : q 0 • wχ' + q 1 • vχ' = 0 := congrArg Subtype.val hq
        have hheq : q 0 • wχ' + q 1 • vχ' = (q 1 * (α' * β')) • D.e₀ + (q 1 * β' ^ 2) • D.e₁ +
            (-(q 1 * α' ^ 2)) • D.e₂ + (q 0 * β') • D.e₃ + (-(q 0 * α')) • D.e₄ := by
          dsimp only [wχ', vχ']
          simp only [smul_add, smul_neg, smul_smul, neg_smul]; abel
        have hK : q 0 • wχ' + q 1 • vχ' ∈ K := by rw [h0]; exact K.zero_mem
        rw [hheq] at hK
        obtain ⟨_, h1, h2, h3, h4⟩ := D.hind _ _ _ _ _ hK
        rcases hχ'_ne with hα' | hβ'
        · have hq0 : q 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h4)).resolve_right hα'
          have hq1 : q 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right
            (pow_ne_zero 2 hα')
          funext i; fin_cases i <;> assumption
        · have hq0 : q 0 = 0 := (mul_eq_zero.mp h3).resolve_right hβ'
          have hq1 : q 1 = 0 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hβ')
          funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hg_inj
    have hu_not_K : u ∉ D.alg.funcKer χ := fun huK => by
      have h0 := (D.alg.mem_funcKer_iff χ u).mp huK D.u₀
      have h1 := (D.alg.mem_funcKer_iff χ u).mp huK D.u₁
      rw [hχ_u] at h0 h1; simp only [D.hμ_u0, D.hμ_u1] at h0 h1
      have hx0 : x = 0 := by linear_combination h0
      have hy0 : y = 0 := by linear_combination -h1
      exact hxy_ne.elim (fun h => h hx0) (fun h => h hy0)
    have hu_ne : u ≠ 0 := fun h => hu_not_K (h ▸ (D.alg.funcKer χ).zero_mem)
    have hdisj_Ku : Disjoint (D.alg.funcKer χ) (Submodule.span (ZMod p) {u}) := by
      rw [Submodule.disjoint_def]
      intro v hvK hvu
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvu
      by_cases hr : r = 0
      · rw [hr, zero_smul]
      · exact absurd (by simpa [hr] using (D.alg.funcKer χ).smul_mem r⁻¹ hvK) hu_not_K
    have hdimS : Module.finrank (ZMod p) S₀ = Module.finrank (ZMod p) (D.alg.funcKer χ) + 1 := by
      rw [finrank_sup_eq_add_of_disjoint_n8 _ _ hdisj_Ku, finrank_span_singleton hu_ne]
    have hdimKχ : Module.finrank (ZMod p) (D.alg.funcKer χ) + 3 = Module.finrank (ZMod p) V := by
      let Φ := (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp D.alg.Γ
      have h1 := finrank_range_add_ker_n8 Φ
      have h2 := hχ_rk α β hαβ_ne
      change D.alg.funcRank χ + Module.finrank (ZMod p) (D.alg.funcKer χ) =
        Module.finrank (ZMod p) V at h1
      rw [h2] at h1; omega
    have hsup := finrank_sup_eq_add_of_disjoint_n8 T₀ S₀ hdisj_TS
    exact codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega)))
  refine ⟨T₀, S₀, ⟨hdisj_TS, hcodisj_TS⟩, fun a ha b hb c _ => ?_,
    Or.inr (Or.inl ⟨rfl, χ, hχ_ne, fun a ha b hb c hc => ?_⟩)⟩
  · have ha' : a ∈ D.alg.funcKer χ' := by
      rw [Submodule.mem_span_pair] at ha; obtain ⟨c1, c2, rfl⟩ := ha
      exact (D.alg.funcKer χ').add_mem ((D.alg.funcKer χ').smul_mem _ hwχ'_mem)
        ((D.alg.funcKer χ').smul_mem _ hvχ'_mem)
    have hb' : b ∈ D.alg.funcKer χ' := by
      rw [Submodule.mem_span_pair] at hb; obtain ⟨c1, c2, rfl⟩ := hb
      exact (D.alg.funcKer χ').add_mem ((D.alg.funcKer χ').smul_mem _ hwχ'_mem)
        ((D.alg.funcKer χ').smul_mem _ hvχ'_mem)
    rw [D.alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ' ((hχ_rk α' β' hχ'_ne).trans D.hW.symm)
      ha' hb', map_zero]
  · obtain ⟨ka, hka, sa, hsa, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨kb, hkb, sb, hsb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨kc, hkc, sc, hsc, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp hsa
    obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hsb
    obtain ⟨rc, rfl⟩ := Submodule.mem_span_singleton.mp hsc
    have hβK : D.alg.β ka kb = 0 :=
      D.alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ ((hχ_rk α β hαβ_ne).trans D.hW.symm) hka hkb
    have hχ_uK : ∀ k ∈ D.alg.funcKer χ, χ (D.alg.Γ u (D.alg.β u k)) = 0 := fun k hk => by
      rw [hKχ_eq] at hk
      obtain ⟨s, hs, k0, hk0, rfl⟩ := Submodule.mem_sup.mp hk
      rw [Submodule.mem_span_pair] at hs; obtain ⟨c1, c2, rfl⟩ := hs
      simp only [map_add, map_smul, hχ_uw, hχ_uv, D.hVK u k0 hk0, smul_zero, add_zero]
    have hχ_Ku : ∀ k ∈ D.alg.funcKer χ, χ (D.alg.Γ u (D.alg.β k u)) = 0 := fun k hk => by
      rw [D.alg.β_skew, map_neg, map_neg, hχ_uK k hk, neg_zero]
    rw [map_add D.alg.Γ, LinearMap.add_apply, map_add χ, (D.alg.mem_funcKer_iff χ kc).mp hkc,
      zero_add, map_smul D.alg.Γ, LinearMap.smul_apply, map_smul χ]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hβK, D.alg.β_self, hχ_uK kb hkb, hχ_Ku ka hka, map_zero, smul_zero, add_zero]

/-- Helper for `h = 5`, `rank A = 2`, given the 5 normalized basis vectors `e₀..e₄` and
the `10`-parameter Jacobi structure: constructs `PartialSplit alg 1`. -/
private theorem partialSplit_h5_rank2_core {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh5 : alg.conjRank = 5)
    (A_lin : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p))
    (u₀ u₁ u₂ : W) (μ₀ μ₁ μ₂ : W →ₗ[ZMod p] ZMod p)
    (hw_dec : ∀ w : W, w = μ₀ w • u₀ + μ₁ w • u₁ + μ₂ w • u₂)
    (hμ_u0 : μ₀ u₀ = 1 ∧ μ₁ u₀ = 0 ∧ μ₂ u₀ = 0)
    (hμ_u1 : μ₀ u₁ = 0 ∧ μ₁ u₁ = 1 ∧ μ₂ u₁ = 0)
    (hμ_u2 : μ₀ u₂ = 0 ∧ μ₁ u₂ = 0 ∧ μ₂ u₂ = 1)
    (e₀ e₁ e₂ e₃ e₄ : V)
    (he0 : ∀ w : W, A_lin (alg.Γ e₀ w) = (μ₀ w, -μ₁ w))
    (he1 : ∀ w : W, A_lin (alg.Γ e₁ w) = (μ₁ w, 0))
    (he2 : ∀ w : W, A_lin (alg.Γ e₂ w) = (0, μ₀ w))
    (he3 : ∀ w : W, A_lin (alg.Γ e₃ w) = (μ₂ w, 0))
    (he4 : ∀ w : W, A_lin (alg.Γ e₄ w) = (0, μ₂ w))
    (hA_inj : Function.Injective A_lin) :
    PartialSplit alg 1 := by
  let K := alg.actionKer
  have hmk0 : ∀ w : W, μ₀ w = 0 → μ₁ w = 0 → μ₂ w = 0 → w = 0 := fun w h0 h1 h2 => by
    rw [hw_dec w, h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hind : ∀ x0 x1 x2 x3 x4 : ZMod p,
      x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄ ∈ K →
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
    intro x0 x1 x2 x3 x4 hm
    have hev : ∀ w : W, A_lin (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄) w) = 0 :=
      fun w => by rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
    have h0 := hev u₀; have h1 := hev u₁; have h2 := hev u₂
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      he0, he1, he2, he3, he4, hμ_u0, hμ_u1, hμ_u2] at h0 h1 h2
    have hx0 : x0 = 0 := by simpa using congrArg Prod.fst h0
    have hx2 : x2 = 0 := by simpa using congrArg Prod.snd h0
    have hx1 : x1 = 0 := by simpa [hx0] using congrArg Prod.fst h1
    have hx3 : x3 = 0 := by simpa using congrArg Prod.fst h2
    have hx4 : x4 = 0 := by simpa using congrArg Prod.snd h2
    exact ⟨hx0, hx1, hx2, hx3, hx4⟩
  let E5 := Submodule.span (ZMod p) ({e₀, e₁, e₂, e₃, e₄} : Set V)
  have hE5_mem : ∀ v : V, v ∈ E5 ↔
      ∃ x0 x1 x2 x3 x4 : ZMod p, x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄ = v := by
    intro v; constructor
    · intro hv
      rw [Submodule.mem_span_insert] at hv; obtain ⟨x0, v1, hv1, rfl⟩ := hv
      rw [Submodule.mem_span_insert] at hv1; obtain ⟨x1, v2, hv2, rfl⟩ := hv1
      rw [Submodule.mem_span_insert] at hv2; obtain ⟨x2, v3, hv3, rfl⟩ := hv2
      rw [Submodule.mem_span_pair] at hv3; obtain ⟨x3, x4, rfl⟩ := hv3
      exact ⟨x0, x1, x2, x3, x4, by abel⟩
    · rintro ⟨x0, x1, x2, x3, x4, rfl⟩
      exact E5.add_mem (E5.add_mem (E5.add_mem (E5.add_mem
        (E5.smul_mem _ (Submodule.subset_span (by simp)))
        (E5.smul_mem _ (Submodule.subset_span (by simp))))
        (E5.smul_mem _ (Submodule.subset_span (by simp))))
        (E5.smul_mem _ (Submodule.subset_span (by simp))))
        (E5.smul_mem _ (Submodule.subset_span (by simp)))
  have hE5_compl : IsCompl E5 K := by
    have hdisj : Disjoint E5 K := by
      rw [Submodule.disjoint_def]
      intro v hvE hvK
      obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := (hE5_mem v).mp hvE
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hind x0 x1 x2 x3 x4 hvK
      simp
    have hE5_dim : 5 ≤ Module.finrank (ZMod p) E5 := by
      let f : (Fin 5 → ZMod p) →ₗ[ZMod p] E5 :=
        { toFun := fun x => ⟨x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ + x 4 • e₄,
            (hE5_mem _).mpr ⟨x 0, x 1, x 2, x 3, x 4, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (by
            change (x 0 + y 0) • e₀ + (x 1 + y 1) • e₁ + (x 2 + y 2) • e₂ +
              (x 3 + y 3) • e₃ + (x 4 + y 4) • e₄ =
              (x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ + x 4 • e₄) +
              (y 0 • e₀ + y 1 • e₁ + y 2 • e₂ + y 3 • e₃ + y 4 • e₄)
            simp only [add_smul]; abel)
          map_smul' := fun r x => Subtype.ext (by
            change (r * x 0) • e₀ + (r * x 1) • e₁ + (r * x 2) • e₂ +
              (r * x 3) • e₃ + (r * x 4) • e₄ =
              r • (x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ + x 4 • e₄)
            simp only [mul_smul, smul_add]) }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have h0 : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ + x 4 • e₄ = 0 :=
          congrArg Subtype.val hx
        have hm : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ + x 4 • e₄ ∈ K := by
          rw [h0]; exact K.zero_mem
        obtain ⟨h0', h1, h2, h3, h4⟩ := hind (x 0) (x 1) (x 2) (x 3) (x 4) hm
        funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hf_inj
    have hsup := finrank_sup_eq_add_of_disjoint_n8 E5 K hdisj
    have hV_dim : Module.finrank (ZMod p) V = 5 + Module.finrank (ZMod p) K := by
      have h1 := finrank_range_add_ker_n8 alg.Γ
      change alg.conjRank + Module.finrank (ZMod p) K = Module.finrank (ZMod p) V at h1
      rw [hh5] at h1; omega
    exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega)))⟩
  have hjacK : ∀ x y : V, ∀ u ∈ K,
      A_lin (alg.Γ x (alg.β y u)) = A_lin (alg.Γ y (alg.β x u)) := fun x y u hu => by
    have hjac := alg.Γ_jacobi x y u
    rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply, zero_add, alg.β_skew u x, map_neg] at hjac
    have heq : alg.Γ x (alg.β y u) = alg.Γ y (alg.β x u) :=
      sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    rw [heq]
  have hβeK : ∀ u ∈ K, alg.β e₀ u = 0 ∧ alg.β e₁ u = 0 ∧ alg.β e₂ u = 0 ∧
      alg.β e₃ u = 0 ∧ alg.β e₄ u = 0 := by
    intro u hu
    have h12 := hjacK e₁ e₂ u hu; rw [he1, he2] at h12
    have h01 := hjacK e₀ e₁ u hu; rw [he0, he1] at h01
    have h02 := hjacK e₀ e₂ u hu; rw [he0, he2] at h02
    have h34 := hjacK e₃ e₄ u hu; rw [he3, he4] at h34
    have h03 := hjacK e₀ e₃ u hu; rw [he0, he3] at h03
    have h13 := hjacK e₁ e₃ u hu; rw [he1, he3] at h13
    have h23 := hjacK e₂ e₃ u hu; rw [he2, he3] at h23
    have h04 := hjacK e₀ e₄ u hu; rw [he0, he4] at h04
    have e2_1 : μ₁ (alg.β e₂ u) = 0 := congrArg Prod.fst h12
    have e1_0 : μ₀ (alg.β e₁ u) = 0 := (congrArg Prod.snd h12).symm
    have e1_1 : μ₁ (alg.β e₁ u) = 0 := neg_eq_zero.mp (congrArg Prod.snd h01)
    have e0_1 : μ₁ (alg.β e₀ u) = 0 := (congrArg Prod.fst h01).symm.trans e1_0
    have e2_0 : μ₀ (alg.β e₂ u) = 0 := congrArg Prod.fst h02
    have e0_0 : μ₀ (alg.β e₀ u) = 0 := by
      have := congrArg Prod.snd h02; rw [e2_1, neg_zero] at this; exact this.symm
    have e4_2 : μ₂ (alg.β e₄ u) = 0 := congrArg Prod.fst h34
    have e3_2 : μ₂ (alg.β e₃ u) = 0 := (congrArg Prod.snd h34).symm
    have e3_1 : μ₁ (alg.β e₃ u) = 0 := neg_eq_zero.mp (congrArg Prod.snd h03)
    have e1_2 : μ₂ (alg.β e₁ u) = 0 := (congrArg Prod.fst h13).symm.trans e3_1
    have e2_2 : μ₂ (alg.β e₂ u) = 0 := (congrArg Prod.fst h23).symm
    have e3_0 : μ₀ (alg.β e₃ u) = 0 := congrArg Prod.snd h23
    have e0_2 : μ₂ (alg.β e₀ u) = 0 := (congrArg Prod.fst h03).symm.trans e3_0
    have e4_0 : μ₀ (alg.β e₄ u) = 0 := congrArg Prod.fst h04
    have e4_1 : μ₁ (alg.β e₄ u) = 0 := by
      have := congrArg Prod.snd h04; rw [e0_2] at this; exact neg_eq_zero.mp this
    exact ⟨hmk0 _ e0_0 e0_1 e0_2, hmk0 _ e1_0 e1_1 e1_2, hmk0 _ e2_0 e2_1 e2_2,
      hmk0 _ e3_0 e3_1 e3_2, hmk0 _ e4_0 e4_1 e4_2⟩
  have hVK : ∀ v : V, ∀ u ∈ K, alg.β v u = 0 := fun v u hu => by
    have hv : v ∈ E5 ⊔ K := by rw [hE5_compl.codisjoint.eq_top]; trivial
    obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨x0, x1, x2, x3, x4, rfl⟩ := (hE5_mem e).mp he
    obtain ⟨h0, h1, h2, h3, h4⟩ := hβeK u hu
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      h0, h1, h2, h3, h4, alg.β_actionKer_eq_zero hk hu, smul_zero, add_zero]
  have hjac3 : ∀ x y z : V,
      A_lin (alg.Γ z (alg.β x y)) + A_lin (alg.Γ x (alg.β y z)) -
      A_lin (alg.Γ y (alg.β x z)) = 0 := fun x y z => by
    have h := congrArg A_lin (alg.Γ_jacobi x y z)
    rw [map_add, map_add, map_zero, alg.β_skew z x, map_neg, map_neg, ← sub_eq_add_neg] at h
    exact h
  let a0 := μ₁ (alg.β e₀ e₁); let a1 := μ₀ (alg.β e₀ e₂); let a2 := μ₁ (alg.β e₀ e₂)
  let a3 := μ₀ (alg.β e₀ e₁); let a4 := μ₂ (alg.β e₀ e₁); let a5 := -μ₂ (alg.β e₀ e₂)
  let a6 := -μ₂ (alg.β e₁ e₂); let a7 := μ₀ (alg.β e₃ e₄); let a8 := μ₁ (alg.β e₃ e₄)
  let a9 := μ₂ (alg.β e₃ e₄)
  have ht012 := hjac3 e₀ e₁ e₂; rw [he2, he0, he1] at ht012
  have ht013 := hjac3 e₀ e₁ e₃; rw [he3, he0, he1] at ht013
  have ht014 := hjac3 e₀ e₁ e₄; rw [he4, he0, he1] at ht014
  have ht023 := hjac3 e₀ e₂ e₃; rw [he3, he0, he2] at ht023
  have ht024 := hjac3 e₀ e₂ e₄; rw [he4, he0, he2] at ht024
  have ht034 := hjac3 e₀ e₃ e₄; rw [he4, he0, he3] at ht034
  have ht123 := hjac3 e₁ e₂ e₃; rw [he3, he1, he2] at ht123
  have ht124 := hjac3 e₁ e₂ e₄; rw [he4, he1, he2] at ht124
  have ht134 := hjac3 e₁ e₃ e₄; rw [he4, he1, he3] at ht134
  have ht234 := hjac3 e₂ e₃ e₄; rw [he4, he2, he3] at ht234
  have hb01 : alg.β e₀ e₁ = a3 • u₀ + a0 • u₁ + a4 • u₂ := hw_dec _
  have hb02 : alg.β e₀ e₂ = a1 • u₀ + a2 • u₁ + (-a5) • u₂ := by
    rw [neg_neg]; exact hw_dec _
  have hb12 : alg.β e₁ e₂ = a2 • u₀ + a3 • u₁ + (-a6) • u₂ := by
    have h0 : μ₀ (alg.β e₁ e₂) = a2 := by
      have h := congrArg Prod.fst ht012
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination h
    have h1 : μ₁ (alg.β e₁ e₂) = a3 := by
      have h := congrArg Prod.snd ht012
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination -h
    rw [hw_dec (alg.β e₁ e₂), h0, h1, neg_neg]
  have hb13 : alg.β e₁ e₃ = 0 := by
    have h0 : μ₀ (alg.β e₁ e₃) = 0 := by
      have h := congrArg Prod.snd ht123
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination -h
    have h1 : μ₁ (alg.β e₁ e₃) = 0 := by
      have h := congrArg Prod.snd ht013
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination -h
    have h2 : μ₂ (alg.β e₁ e₃) = 0 := by
      have h := congrArg Prod.snd ht134
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination h
    exact hmk0 _ h0 h1 h2
  have hb24 : alg.β e₂ e₄ = 0 := by
    have h0 : μ₀ (alg.β e₂ e₄) = 0 := by
      have h := congrArg Prod.fst ht024
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination h
    have h1 : μ₁ (alg.β e₂ e₄) = 0 := by
      have h := congrArg Prod.fst ht124
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination h
    have h2 : μ₂ (alg.β e₂ e₄) = 0 := by
      have h := congrArg Prod.fst ht234
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination -h
    exact hmk0 _ h0 h1 h2
  have hb23 : alg.β e₂ e₃ = a5 • u₀ + a6 • u₁ + (-a7) • u₂ := by
    have h0 : μ₀ (alg.β e₂ e₃) = a5 := by
      have h := congrArg Prod.fst ht023
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination h
    have h1 : μ₁ (alg.β e₂ e₃) = a6 := by
      have h := congrArg Prod.fst ht123
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination h
    have h2 : μ₂ (alg.β e₂ e₃) = -a7 := by
      have h := congrArg Prod.snd ht234
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination h
    rw [hw_dec (alg.β e₂ e₃), h0, h1, h2]
  have hb03 : alg.β e₀ e₃ = (-a6) • u₀ + a4 • u₁ + a8 • u₂ := by
    have h0 : μ₀ (alg.β e₀ e₃) = -a6 := by
      have h1 := congrArg Prod.snd ht023; have h2 := congrArg Prod.fst ht123
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h1 h2
      linear_combination -h1 - h2
    have h1 : μ₁ (alg.β e₀ e₃) = a4 := by
      have h1 := congrArg Prod.fst ht013; have h2 := congrArg Prod.snd ht123
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h1 h2
      linear_combination -h1 - h2
    have h2 : μ₂ (alg.β e₀ e₃) = a8 := by
      have h := congrArg Prod.snd ht034
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination h
    rw [hw_dec (alg.β e₀ e₃), h0, h1, h2]
  have hb14 : alg.β e₁ e₄ = (-a6) • u₀ + a4 • u₁ + a8 • u₂ := by
    have h0 : μ₀ (alg.β e₁ e₄) = -a6 := by
      have h := congrArg Prod.snd ht124
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination -h
    have h1 : μ₁ (alg.β e₁ e₄) = a4 := by
      have h := congrArg Prod.snd ht014
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h; linear_combination -h
    have h2 : μ₂ (alg.β e₁ e₄) = a8 := by
      have h := congrArg Prod.fst ht134
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination -h
    rw [hw_dec (alg.β e₁ e₄), h0, h1, h2]
  have hb04 : alg.β e₀ e₄ = (-a5) • u₀ + (-a6) • u₁ + a7 • u₂ := by
    have h0 : μ₀ (alg.β e₀ e₄) = -a5 := by
      have h1 := congrArg Prod.snd ht024; have h2 := congrArg Prod.fst ht124
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h1 h2
      linear_combination -h1 - h2
    have h1 : μ₁ (alg.β e₀ e₄) = -a6 := by
      have h1 := congrArg Prod.fst ht014; have h2 := congrArg Prod.snd ht124
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at h1 h2
      linear_combination -h1 - h2
    have h2 : μ₂ (alg.β e₀ e₄) = a7 := by
      have h := congrArg Prod.fst ht034
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero] at h; linear_combination -h
    rw [hw_dec (alg.β e₀ e₄), h0, h1, h2]
  have hb34 : alg.β e₃ e₄ = a7 • u₀ + a8 • u₁ + a9 • u₂ := hw_dec _
  let mkChi : ZMod p → ZMod p → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := fun α β =>
    (α • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) +
      β • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp A_lin
  have hchi_ne : ∀ α β : ZMod p, (α ≠ 0 ∨ β ≠ 0) → mkChi α β ≠ 0 := fun α β hab h0 => by
    have hA_surj : Function.Surjective A_lin :=
      LinearMap.injective_iff_surjective.mp hA_inj
    obtain ⟨d1, hd1⟩ := hA_surj (1, 0)
    obtain ⟨d2, hd2⟩ := hA_surj (0, 1)
    have hα : α = 0 := by
      have := LinearMap.congr_fun h0 d1
      simpa [mkChi, hd1] using this
    have hβ : β = 0 := by
      have := LinearMap.congr_fun h0 d2
      simpa [mkChi, hd2] using this
    exact hab.elim (fun h => h hα) (fun h => h hβ)
  have hchi_eval : ∀ (α β x0 x1 x2 x3 x4 : ZMod p) (w : W),
      mkChi α β (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂ + x3 • e₃ + x4 • e₄) w) =
      (α * x0 + β * x2) * μ₀ w + (α * x1 - β * x0) * μ₁ w + (α * x3 + β * x4) * μ₂ w := by
    intro α β x0 x1 x2 x3 x4 w
    dsimp only [mkChi]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_smul, he0, he1, he2, he3, he4,
      smul_eq_mul]
    ring
  let D : H5Rank2Data p V W :=
    { alg, hW, hh5, A_lin, hA_inj, u₀, u₁, u₂, μ₀, μ₁, μ₂, hw_dec, hμ_u0, hμ_u1, hμ_u2,
      e₀, e₁, e₂, e₃, e₄, he0, he1, he2, he3, he4, hind, hE5_mem, hE5_compl, hVK,
      a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      hb01, hb02, hb12, hb13, hb24, hb23, hb03, hb14, hb04, hb34, mkChi, hchi_ne, hchi_eval }
  by_cases ha789 : a7 = 0 ∧ a8 = 0 ∧ a9 = 0
  · exact partialSplit_h5_rank2_subcase1 D ha789.1 ha789.2.1 ha789.2.2
  · exact partialSplit_h5_rank2_subcase2 D (by tauto)

/-- Case `h = 5` (`dim W = 3`, all `p ≥ 2`, arbitrary `K`): always admits `PartialSplit alg 1`. -/
theorem partialSplit_of_conjRank_five {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh5 : alg.conjRank = 5) :
    PartialSplit alg 1 := by
  let bW := (Module.finBasis (ZMod p) W).reindex (finCongr hW)
  let toVec6 : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p] (Fin 6 → ZMod p) :=
    { toFun := fun X => ![(X (bW 0)).1, (X (bW 1)).1, (X (bW 2)).1,
        (X (bW 0)).2, (X (bW 1)).2, (X (bW 2)).2]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  have htoVec6_inj : Function.Injective toVec6 := by
    rw [injective_iff_map_eq_zero]
    intro X hX; apply bW.ext; intro i; fin_cases i
    · exact Prod.ext (congrFun hX 0) (congrFun hX 3)
    · exact Prod.ext (congrFun hX 1) (congrFun hX 4)
    · exact Prod.ext (congrFun hX 2) (congrFun hX 5)
  let R5 : Submodule (ZMod p) (Fin 6 → ZMod p) := LinearMap.range (toVec6.comp alg.Γ)
  have hR5_dim : Module.finrank (ZMod p) R5 = 5 := by
    rw [show R5 = (LinearMap.range alg.Γ).map toVec6 from LinearMap.range_comp _ _,
      finrank_map_eq_of_inj_n8 htoVec6_inj]; exact hh5
  -- Find nonzero `a : Fin 6 → ZMod p` killing `R5`.
  have hex_a : ∃ a : Fin 6 → ZMod p, a ≠ 0 ∧ ∀ v : V,
      a 0 * (alg.Γ v (bW 0)).1 + a 1 * (alg.Γ v (bW 1)).1 + a 2 * (alg.Γ v (bW 2)).1 +
      a 3 * (alg.Γ v (bW 0)).2 + a 4 * (alg.Γ v (bW 1)).2 + a 5 * (alg.Γ v (bW 2)).2 = 0 := by
    let ev6 : (Fin 6 → ZMod p) →ₗ[ZMod p] (R5 →ₗ[ZMod p] ZMod p) :=
      { toFun := fun a =>
          { toFun := fun x => ∑ i : Fin 6, a i * x.1 i
            map_add' := fun _ _ => by
              simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring }
        map_add' := fun _ _ => LinearMap.ext fun _ => by
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
            add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by
          simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker ev6) := by
      have h1 := finrank_range_add_ker_n8 ev6
      have h2 : Module.finrank (ZMod p) (LinearMap.range ev6) ≤ 5 :=
        (Submodule.finrank_le _).trans (by
          rw [finrank_linearMap_eq_n8, hR5_dim, Module.finrank_self, mul_one])
      have h3 : Module.finrank (ZMod p) (Fin 6 → ZMod p) = 6 := by simp
      omega
    have hex : ∃ a : Fin 6 → ZMod p, a ≠ 0 ∧ ev6 a = 0 := by
      by_contra hall; push Not at hall
      have hbot : LinearMap.ker ev6 = ⊥ := eq_bot_iff.mpr fun a ha => by
        by_contra hne; exact hall a hne (LinearMap.mem_ker.mp ha)
      rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨a, ha_ne, ha0⟩ := hex
    refine ⟨a, ha_ne, fun v => ?_⟩
    have hv := LinearMap.congr_fun ha0 ⟨toVec6 (alg.Γ v), ⟨v, rfl⟩⟩
    simpa [ev6, toVec6, Fin.sum_univ_six, add_assoc] using hv
  obtain ⟨a, ha_ne, ha_eq⟩ := hex_a
  have hR5_eq_ker : ∀ x : Fin 6 → ZMod p,
      a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5 = 0 →
      ∃ v : V, (alg.Γ v (bW 0)).1 = x 0 ∧ (alg.Γ v (bW 1)).1 = x 1 ∧ (alg.Γ v (bW 2)).1 = x 2 ∧
        (alg.Γ v (bW 0)).2 = x 3 ∧ (alg.Γ v (bW 1)).2 = x 4 ∧ (alg.Γ v (bW 2)).2 = x 5 := by
    let L_a : (Fin 6 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5
        map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL_ne : L_a ≠ 0 := fun h0 => ha_ne (funext fun i => by
      have hi := LinearMap.congr_fun h0 (Pi.single i 1)
      fin_cases i <;> simp [L_a] at hi <;> exact hi)
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L_a) = 5 := by
      have h1 := finrank_range_add_ker_n8 L_a
      have hrg : Module.finrank (ZMod p) (LinearMap.range L_a) = 1 := by
        have hle : Module.finrank (ZMod p) (LinearMap.range L_a) ≤ 1 :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
        have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range L_a) := by
          by_contra h0
          have hb : LinearMap.range L_a = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          exact hL_ne (LinearMap.ext fun x => (Submodule.mem_bot _).mp
            (hb ▸ LinearMap.mem_range_self L_a x))
        omega
      have h6 : Module.finrank (ZMod p) (Fin 6 → ZMod p) = 6 := by simp
      omega
    have hle : R5 ≤ LinearMap.ker L_a := by rintro _ ⟨v, rfl⟩; exact ha_eq v
    have heq : R5 = LinearMap.ker L_a :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hR5_dim, hker_dim])
    intro x hx
    obtain ⟨v, hv⟩ : x ∈ R5 := heq ▸ LinearMap.mem_ker.mpr hx
    exact ⟨v, congrFun hv 0, congrFun hv 1, congrFun hv 2,
      congrFun hv 3, congrFun hv 4, congrFun hv 5⟩
  -- Helper: finish `rank A = 2` given any permutation of basis `(b0, b1, b2)` with nonzero
  -- leading minor `d0 * d4 - d1 * d3 ≠ 0`.
  have finish_rank2 : ∀ (b' : Module.Basis (Fin 3) (ZMod p) W) (d : Fin 6 → ZMod p),
      (∀ x : Fin 6 → ZMod p,
        d 0 * x 0 + d 1 * x 1 + d 2 * x 2 + d 3 * x 3 + d 4 * x 4 + d 5 * x 5 = 0 →
        ∃ v : V, (alg.Γ v (b' 0)).1 = x 0 ∧ (alg.Γ v (b' 1)).1 = x 1 ∧
          (alg.Γ v (b' 2)).1 = x 2 ∧ (alg.Γ v (b' 0)).2 = x 3 ∧
          (alg.Γ v (b' 1)).2 = x 4 ∧ (alg.Γ v (b' 2)).2 = x 5) →
      d 0 * d 4 - d 1 * d 3 ≠ 0 → PartialSplit alg 1 := by
    intro b' d hker' hΔ
    let Δ := d 0 * d 4 - d 1 * d 3
    let c0 := (d 4 * d 2 - d 1 * d 5) * Δ⁻¹
    let c1 := (-d 3 * d 2 + d 0 * d 5) * Δ⁻¹
    have hc01 : d 0 * c0 + d 1 * c1 = d 2 := by
      calc d 0 * c0 + d 1 * c1 = d 2 * (Δ * Δ⁻¹) := by dsimp only [c0, c1, Δ]; ring
        _ = d 2 := by rw [mul_inv_cancel₀ hΔ, mul_one]
    have hc34 : d 3 * c0 + d 4 * c1 = d 5 := by
      calc d 3 * c0 + d 4 * c1 = d 5 * (Δ * Δ⁻¹) := by dsimp only [c0, c1, Δ]; ring
        _ = d 5 := by rw [mul_inv_cancel₀ hΔ, mul_one]
    let u₀ : W := b' 0 + c0 • b' 2
    let u₁ : W := b' 1 + c1 • b' 2
    let u₂ : W := b' 2
    let μ₀ : W →ₗ[ZMod p] ZMod p := b'.coord 0
    let μ₁ : W →ₗ[ZMod p] ZMod p := b'.coord 1
    let μ₂ : W →ₗ[ZMod p] ZMod p := b'.coord 2 - c0 • b'.coord 0 - c1 • b'.coord 1
    have hw_dec : ∀ w : W, w = μ₀ w • u₀ + μ₁ w • u₁ + μ₂ w • u₂ := fun w => by
      have hw : w = b'.coord 0 w • b' 0 + b'.coord 1 w • b' 1 + b'.coord 2 w • b' 2 := by
        have h := (b'.sum_repr w).symm; rw [Fin.sum_univ_three] at h; exact h
      conv_lhs => rw [hw]
      dsimp only [μ₀, μ₁, μ₂, u₀, u₁, u₂]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_add, sub_smul,
        smul_smul, mul_comm c0, mul_comm c1]
      abel
    have hμ_u0 : μ₀ u₀ = 1 ∧ μ₁ u₀ = 0 ∧ μ₂ u₀ = 0 := by
      have h00 : b'.coord 0 (b' 0) = 1 := by simp
      have h01 : b'.coord 1 (b' 0) = 0 := by simp
      have h02 : b'.coord 2 (b' 0) = 0 := by simp
      have h20 : b'.coord 0 (b' 2) = 0 := by simp
      have h21 : b'.coord 1 (b' 2) = 0 := by simp
      have h22 : b'.coord 2 (b' 2) = 1 := by simp
      dsimp only [μ₀, μ₁, μ₂, u₀]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
        h00, h01, h02, h20, h21, h22]
      exact ⟨by ring, by ring, by ring⟩
    have hμ_u1 : μ₀ u₁ = 0 ∧ μ₁ u₁ = 1 ∧ μ₂ u₁ = 0 := by
      have h10 : b'.coord 0 (b' 1) = 0 := by simp
      have h11 : b'.coord 1 (b' 1) = 1 := by simp
      have h12 : b'.coord 2 (b' 1) = 0 := by simp
      have h20 : b'.coord 0 (b' 2) = 0 := by simp
      have h21 : b'.coord 1 (b' 2) = 0 := by simp
      have h22 : b'.coord 2 (b' 2) = 1 := by simp
      dsimp only [μ₀, μ₁, μ₂, u₁]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
        h10, h11, h12, h20, h21, h22]
      exact ⟨by ring, by ring, by ring⟩
    have hμ_u2 : μ₀ u₂ = 0 ∧ μ₁ u₂ = 0 ∧ μ₂ u₂ = 1 :=
      ⟨by simp [μ₀, u₂], by simp [μ₁, u₂], by simp [μ₂, u₂]⟩
    let A_lin : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
      { toFun := fun v => (d 0 * v.1 + d 3 * v.2, d 1 * v.1 + d 4 * v.2)
        map_add' := fun _ _ => by ext <;> simp <;> ring
        map_smul' := fun _ _ => by ext <;> simp <;> ring }
    have hA_inj : Function.Injective A_lin := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v1, v2⟩ hv
      have h1 : d 0 * v1 + d 3 * v2 = 0 := congrArg Prod.fst hv
      have h2 : d 1 * v1 + d 4 * v2 = 0 := congrArg Prod.snd hv
      apply Prod.ext
      · apply mul_right_cancel₀ hΔ
        calc v1 * Δ = d 4 * (d 0 * v1 + d 3 * v2) - d 3 * (d 1 * v1 + d 4 * v2) := by
              dsimp only [Δ]; ring
          _ = 0 * Δ := by rw [h1, h2]; ring
      · apply mul_right_cancel₀ hΔ
        calc v2 * Δ = d 0 * (d 1 * v1 + d 4 * v2) - d 1 * (d 0 * v1 + d 3 * v2) := by
              dsimp only [Δ]; ring
          _ = 0 * Δ := by rw [h1, h2]; ring
    have hsol : ∀ m00 m01 m02 m10 m11 m12 : ZMod p, m00 + m11 = 0 →
        ∃ v : V, ∀ w : W, A_lin (alg.Γ v w) =
          (m00 * μ₀ w + m01 * μ₁ w + m02 * μ₂ w, m10 * μ₀ w + m11 * μ₁ w + m12 * μ₂ w) := by
      intro m00 m01 m02 m10 m11 m12 htr
      let n00 := m00 - c0 * m02; let n10 := m10 - c0 * m12
      let n01 := m01 - c1 * m02; let n11 := m11 - c1 * m12
      let x0 := (d 4 * n00 - d 3 * n10) * Δ⁻¹
      let x1 := (d 4 * n01 - d 3 * n11) * Δ⁻¹
      let x2 := (d 4 * m02 - d 3 * m12) * Δ⁻¹
      let x3 := (-d 1 * n00 + d 0 * n10) * Δ⁻¹
      let x4 := (-d 1 * n01 + d 0 * n11) * Δ⁻¹
      let x5 := (-d 1 * m02 + d 0 * m12) * Δ⁻¹
      have ha03 : d 0 * x0 + d 3 * x3 = n00 := by
        calc _ = n00 * (Δ * Δ⁻¹) := by dsimp only [x0, x3, Δ]; ring
          _ = n00 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      have ha14 : d 1 * x0 + d 4 * x3 = n10 := by
        calc _ = n10 * (Δ * Δ⁻¹) := by dsimp only [x0, x3, Δ]; ring
          _ = n10 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      have hb03 : d 0 * x1 + d 3 * x4 = n01 := by
        calc _ = n01 * (Δ * Δ⁻¹) := by dsimp only [x1, x4, Δ]; ring
          _ = n01 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      have hb14 : d 1 * x1 + d 4 * x4 = n11 := by
        calc _ = n11 * (Δ * Δ⁻¹) := by dsimp only [x1, x4, Δ]; ring
          _ = n11 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      have hc03 : d 0 * x2 + d 3 * x5 = m02 := by
        calc _ = m02 * (Δ * Δ⁻¹) := by dsimp only [x2, x5, Δ]; ring
          _ = m02 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      have hc14 : d 1 * x2 + d 4 * x5 = m12 := by
        calc _ = m12 * (Δ * Δ⁻¹) := by dsimp only [x2, x5, Δ]; ring
          _ = m12 := by rw [mul_inv_cancel₀ hΔ, mul_one]
      let x : Fin 6 → ZMod p := ![x0, x1, x2, x3, x4, x5]
      have horth : d 0 * x 0 + d 1 * x 1 + d 2 * x 2 + d 3 * x 3 + d 4 * x 4 + d 5 * x 5 = 0 := by
        change d 0 * x0 + d 1 * x1 + d 2 * x2 + d 3 * x3 + d 4 * x4 + d 5 * x5 = 0
        rw [← hc01, ← hc34]
        calc _ = (d 0 * x0 + d 3 * x3) + (d 1 * x1 + d 4 * x4) +
              c0 * (d 0 * x2 + d 3 * x5) + c1 * (d 1 * x2 + d 4 * x5) := by ring
          _ = n00 + n11 + c0 * m02 + c1 * m12 := by rw [ha03, hb14, hc03, hc14]
          _ = m00 + m11 := by dsimp only [n00, n11]; ring
          _ = 0 := htr
      obtain ⟨v, hv0, hv1, hv2, hv3, hv4, hv5⟩ := hker' x horth
      change (alg.Γ v (b' 0)).1 = x0 at hv0; change (alg.Γ v (b' 1)).1 = x1 at hv1
      change (alg.Γ v (b' 2)).1 = x2 at hv2; change (alg.Γ v (b' 0)).2 = x3 at hv3
      change (alg.Γ v (b' 1)).2 = x4 at hv4; change (alg.Γ v (b' 2)).2 = x5 at hv5
      refine ⟨v, fun w => ?_⟩
      have hw : w = b'.coord 0 w • b' 0 + b'.coord 1 w • b' 1 + b'.coord 2 w • b' 2 := by
        have h := (b'.sum_repr w).symm; rw [Fin.sum_univ_three] at h; exact h
      conv_lhs => rw [hw]
      simp only [map_add, map_smul]
      ext
      · simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst,
          smul_eq_mul, hv0, hv1, hv2, hv3, hv4, hv5, μ₀, μ₁, μ₂, LinearMap.sub_apply,
          LinearMap.smul_apply]
        calc _ = b'.coord 0 w * n00 + b'.coord 1 w * n01 + b'.coord 2 w * m02 := by
              rw [← ha03, ← hb03, ← hc03]
          _ = _ := by dsimp only [n00, n01]; ring
      · simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, hv0, hv1, hv2, hv3, hv4, hv5, μ₀, μ₁, μ₂, LinearMap.sub_apply,
          LinearMap.smul_apply]
        calc _ = b'.coord 0 w * n10 + b'.coord 1 w * n11 + b'.coord 2 w * m12 := by
              rw [← ha14, ← hb14, ← hc14]
          _ = _ := by dsimp only [n10, n11]; ring
    obtain ⟨e₀, he0'⟩ := hsol 1 0 0 0 (-1) 0 (by ring)
    obtain ⟨e₁, he1'⟩ := hsol 0 1 0 0 0 0 (by ring)
    obtain ⟨e₂, he2'⟩ := hsol 0 0 0 1 0 0 (by ring)
    obtain ⟨e₃, he3'⟩ := hsol 0 0 1 0 0 0 (by ring)
    obtain ⟨e₄, he4'⟩ := hsol 0 0 0 0 0 1 (by ring)
    exact partialSplit_h5_rank2_core alg hW hh5 A_lin u₀ u₁ u₂ μ₀ μ₁ μ₂ hw_dec
      hμ_u0 hμ_u1 hμ_u2 e₀ e₁ e₂ e₃ e₄
      (fun w => by simpa using he0' w) (fun w => by simpa using he1' w)
      (fun w => by simpa using he2' w) (fun w => by simpa using he3' w)
      (fun w => by simpa using he4' w) hA_inj
  -- Check the three `2 × 2` minors of `A`.
  by_cases hm01 : a 0 * a 4 - a 1 * a 3 ≠ 0
  · exact finish_rank2 bW a hR5_eq_ker hm01
  · by_cases hm02 : a 0 * a 5 - a 2 * a 3 ≠ 0
    · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
      let b' := bW.reindex σ
      let d : Fin 6 → ZMod p := ![a 0, a 2, a 1, a 3, a 5, a 4]
      refine finish_rank2 b' d (fun x hx => ?_) (by change a 0 * a 5 - a 2 * a 3 ≠ 0; exact hm02)
      let y : Fin 6 → ZMod p := ![x 0, x 2, x 1, x 3, x 5, x 4]
      have hy : a 0 * y 0 + a 1 * y 1 + a 2 * y 2 + a 3 * y 3 + a 4 * y 4 + a 5 * y 5 = 0 := by
        change a 0 * x 0 + a 1 * x 2 + a 2 * x 1 + a 3 * x 3 + a 4 * x 5 + a 5 * x 4 = 0
        change a 0 * x 0 + a 2 * x 1 + a 1 * x 2 + a 3 * x 3 + a 5 * x 4 + a 4 * x 5 = 0 at hx
        linear_combination hx
      obtain ⟨v, h0, h1, h2, h3, h4, h5⟩ := hR5_eq_ker y hy
      change (alg.Γ v (bW 0)).1 = x 0 at h0; change (alg.Γ v (bW 1)).1 = x 2 at h1
      change (alg.Γ v (bW 2)).1 = x 1 at h2; change (alg.Γ v (bW 0)).2 = x 3 at h3
      change (alg.Γ v (bW 1)).2 = x 5 at h4; change (alg.Γ v (bW 2)).2 = x 4 at h5
      have hb0 : b' 0 = bW 0 := by
        simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
      have hb1 : b' 1 = bW 2 := by
        simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
      have hb2 : b' 2 = bW 1 := by
        simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
      exact ⟨v, by rw [hb0, h0], by rw [hb1, h2], by rw [hb2, h1],
        by rw [hb0, h3], by rw [hb1, h5], by rw [hb2, h4]⟩
    · by_cases hm12 : a 1 * a 5 - a 2 * a 4 ≠ 0
      · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
        let b' := bW.reindex σ
        let d : Fin 6 → ZMod p := ![a 2, a 1, a 0, a 5, a 4, a 3]
        refine finish_rank2 b' d (fun x hx => ?_) (by
          change a 2 * a 4 - a 1 * a 5 ≠ 0
          exact fun h => hm12 (by linear_combination -h))
        let y : Fin 6 → ZMod p := ![x 2, x 1, x 0, x 5, x 4, x 3]
        have hy : a 0 * y 0 + a 1 * y 1 + a 2 * y 2 + a 3 * y 3 + a 4 * y 4 + a 5 * y 5 = 0 := by
          change a 0 * x 2 + a 1 * x 1 + a 2 * x 0 + a 3 * x 5 + a 4 * x 4 + a 5 * x 3 = 0
          change a 2 * x 0 + a 1 * x 1 + a 0 * x 2 + a 5 * x 3 + a 4 * x 4 + a 3 * x 5 = 0 at hx
          linear_combination hx
        obtain ⟨v, h0, h1, h2, h3, h4, h5⟩ := hR5_eq_ker y hy
        change (alg.Γ v (bW 0)).1 = x 2 at h0; change (alg.Γ v (bW 1)).1 = x 1 at h1
        change (alg.Γ v (bW 2)).1 = x 0 at h2; change (alg.Γ v (bW 0)).2 = x 5 at h3
        change (alg.Γ v (bW 1)).2 = x 4 at h4; change (alg.Γ v (bW 2)).2 = x 3 at h5
        have hb0 : b' 0 = bW 2 := by
          simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
        have hb1 : b' 1 = bW 1 := by
          simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
        have hb2 : b' 2 = bW 0 := by
          simp only [b', σ, Module.Basis.reindex_apply]; exact congrArg bW (by decide)
        exact ⟨v, by rw [hb0, h2], by rw [hb1, h1], by rw [hb2, h0],
          by rw [hb0, h5], by rw [hb1, h4], by rw [hb2, h3]⟩
      · -- All three `2 × 2` minors vanish: `rank A = 1`, factor `a = (r0, r1) ⊗ (s0, s1, s2)`!
        push Not at hm01 hm02 hm12
        have hfac : ∃ (r0 r1 s0 s1 s2 : ZMod p), (r0 ≠ 0 ∨ r1 ≠ 0) ∧
            a 0 = r0 * s0 ∧ a 1 = r0 * s1 ∧ a 2 = r0 * s2 ∧
            a 3 = r1 * s0 ∧ a 4 = r1 * s1 ∧ a 5 = r1 * s2 := by
          by_cases h0 : a 0 ≠ 0
          · refine ⟨1, a 3 * (a 0)⁻¹, a 0, a 1, a 2, Or.inl one_ne_zero, by ring, by ring,
              by ring, by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one], ?_, ?_⟩
            · calc a 4 = (a 0)⁻¹ * (a 0 * a 4) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
                _ = (a 0)⁻¹ * (a 1 * a 3) := by rw [sub_eq_zero.mp hm01]
                _ = a 3 * (a 0)⁻¹ * a 1 := by ring
            · calc a 5 = (a 0)⁻¹ * (a 0 * a 5) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
                _ = (a 0)⁻¹ * (a 2 * a 3) := by rw [sub_eq_zero.mp hm02]
                _ = a 3 * (a 0)⁻¹ * a 2 := by ring
          · push Not at h0
            by_cases h1 : a 1 ≠ 0
            · have h3 : a 3 = 0 := by
                rw [h0, zero_mul, zero_sub, neg_eq_zero] at hm01
                exact (mul_eq_zero.mp hm01).resolve_left h1
              refine ⟨1, a 4 * (a 1)⁻¹, 0, a 1, a 2, Or.inl one_ne_zero, by rw [h0, mul_zero],
                by ring, by ring, by rw [h3, mul_zero],
                by rw [mul_assoc, inv_mul_cancel₀ h1, mul_one], ?_⟩
              calc a 5 = (a 1)⁻¹ * (a 1 * a 5) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
                _ = (a 1)⁻¹ * (a 2 * a 4) := by rw [sub_eq_zero.mp hm12]
                _ = a 4 * (a 1)⁻¹ * a 2 := by ring
            · push Not at h1
              by_cases h2 : a 2 ≠ 0
              · have h3 : a 3 = 0 := by
                  rw [h0, zero_mul, zero_sub, neg_eq_zero] at hm02
                  exact (mul_eq_zero.mp hm02).resolve_left h2
                have h4 : a 4 = 0 := by
                  rw [h1, zero_mul, zero_sub, neg_eq_zero] at hm12
                  exact (mul_eq_zero.mp hm12).resolve_left h2
                exact ⟨a 2, a 5, 0, 0, 1, Or.inl h2, by rw [h0, mul_zero], by rw [h1, mul_zero],
                  by ring, by rw [h3, mul_zero], by rw [h4, mul_zero], by ring⟩
              · push Not at h2
                exact ⟨0, 1, a 3, a 4, a 5, Or.inr one_ne_zero,
                  by rw [h0, zero_mul], by rw [h1, zero_mul], by rw [h2, zero_mul],
                  by ring, by ring, by ring⟩
        obtain ⟨r0, r1, s0, s1, s2, hr_ne, ha0, ha1, ha2, ha3, ha4, ha5⟩ := hfac
        exact partialSplit_h5_rank1 alg hW bW a hR5_eq_ker ha_eq r0 r1 s0 s1 s2 hr_ne
          ha0 ha1 ha2 ha3 ha4 ha5

end N8H5

/-! ### 3. Case `h = 2` (`dim W = 3`, `∀ χ ≠ 0, d(χ) = 2`, all `p ≥ 2`, arbitrary `K`) -/

section N8H2

/-- Explicit `𝔽_{p²}` multiplication on `ZMod p × ZMod p` for irreducible `t² + c₂ t + c₁`. -/
def k2Mul {p : ℕ} (c₁ c₂ : ZMod p) (a b : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (a.1 * b.1 - c₁ * a.2 * b.2, a.1 * b.2 + a.2 * b.1 - c₂ * a.2 * b.2)

/-- Right companion action `(a₁, a₂) ↦ (a₁, a₂) (x I + y C)` for `C² + c₂ C + c₁ I = 0`. -/
def k2Act {p : ℕ} (c₁ c₂ : ZMod p) (a z : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (z.1 * a.1 + z.2 * a.2, z.1 * a.2 - z.2 * (c₁ * a.1 + c₂ * a.2))

theorem k2Mul_zero_right {p : ℕ} (c₁ c₂ : ZMod p) (a : ZMod p × ZMod p) :
    k2Mul c₁ c₂ a 0 = 0 := by
  ext <;> simp [k2Mul]

theorem k2Mul_add_left {p : ℕ} (c₁ c₂ : ZMod p) (a b d : ZMod p × ZMod p) :
    k2Mul c₁ c₂ (a + b) d = k2Mul c₁ c₂ a d + k2Mul c₁ c₂ b d := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_add_right {p : ℕ} (c₁ c₂ : ZMod p) (a b d : ZMod p × ZMod p) :
    k2Mul c₁ c₂ a (b + d) = k2Mul c₁ c₂ a b + k2Mul c₁ c₂ a d := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_smul_left {p : ℕ} (c₁ c₂ r : ZMod p) (a b : ZMod p × ZMod p) :
    k2Mul c₁ c₂ (r • a) b = r • k2Mul c₁ c₂ a b := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_smul_right {p : ℕ} (c₁ c₂ r : ZMod p) (a b : ZMod p × ZMod p) :
    k2Mul c₁ c₂ a (r • b) = r • k2Mul c₁ c₂ a b := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_assoc {p : ℕ} (c₁ c₂ : ZMod p) (a b d : ZMod p × ZMod p) :
    k2Mul c₁ c₂ (k2Mul c₁ c₂ a b) d = k2Mul c₁ c₂ a (k2Mul c₁ c₂ b d) := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_comm {p : ℕ} (c₁ c₂ : ZMod p) (a b : ZMod p × ZMod p) :
    k2Mul c₁ c₂ a b = k2Mul c₁ c₂ b a := by
  ext <;> simp [k2Mul] <;> ring

theorem k2Mul_one_right {p : ℕ} (c₁ c₂ : ZMod p) (a : ZMod p × ZMod p) :
    k2Mul c₁ c₂ a (1, 0) = a := by
  ext <;> simp [k2Mul]

theorem k2Mul_eq_zero_iff {p : ℕ} [Fact p.Prime] {c₁ c₂ : ZMod p}
    (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0) {a b : ZMod p × ZMod p} :
    k2Mul c₁ c₂ a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_contra hne; push Not at hne
    have hnorm : ∀ z : ZMod p × ZMod p, z ≠ 0 → z.1 ^ 2 - c₂ * z.1 * z.2 + c₁ * z.2 ^ 2 ≠ 0 := by
      intro z hz h0
      by_cases h2 : z.2 = 0
      · rw [h2, mul_zero, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero] at h0
        exact hz (Prod.ext (mul_self_eq_zero.mp (by rwa [← sq])) h2)
      · have hir := hirr (-z.1 * z.2⁻¹)
        apply hir
        apply mul_right_cancel₀ (pow_ne_zero 2 h2)
        calc ((-z.1 * z.2⁻¹) ^ 2 + c₂ * (-z.1 * z.2⁻¹) + c₁) * z.2 ^ 2
            = z.1 ^ 2 * (z.2⁻¹ * z.2) ^ 2 - c₂ * z.1 * z.2 * (z.2⁻¹ * z.2) + c₁ * z.2 ^ 2 := by
                ring
          _ = z.1 ^ 2 - c₂ * z.1 * z.2 + c₁ * z.2 ^ 2 := by rw [inv_mul_cancel₀ h2]; ring
          _ = 0 * z.2 ^ 2 := by rw [h0, zero_mul]
    have hmul : (k2Mul c₁ c₂ a b).1 ^ 2 - c₂ * (k2Mul c₁ c₂ a b).1 * (k2Mul c₁ c₂ a b).2 +
        c₁ * (k2Mul c₁ c₂ a b).2 ^ 2 =
        (a.1 ^ 2 - c₂ * a.1 * a.2 + c₁ * a.2 ^ 2) *
        (b.1 ^ 2 - c₂ * b.1 * b.2 + c₁ * b.2 ^ 2) := by
      dsimp only [k2Mul]; ring
    rw [h] at hmul
    simp only [Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      add_zero] at hmul
    exact mul_ne_zero (hnorm a hne.1) (hnorm b hne.2) hmul.symm
  · rintro (rfl | rfl)
    · rw [k2Mul_comm, k2Mul_zero_right]
    · exact k2Mul_zero_right c₁ c₂ a

theorem k2Act_bijective {p : ℕ} [Fact p.Prime] {c₁ c₂ : ZMod p}
    (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0) {z : ZMod p × ZMod p} (hz : z ≠ 0) :
    Function.Bijective (fun a : ZMod p × ZMod p => k2Act c₁ c₂ a z) := by
  have hnorm : z.1 ^ 2 - c₂ * z.1 * z.2 + c₁ * z.2 ^ 2 ≠ 0 := by
    intro h0
    by_cases h2 : z.2 = 0
    · rw [h2, mul_zero, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero] at h0
      exact hz (Prod.ext (mul_self_eq_zero.mp (by rwa [← sq])) h2)
    · apply hirr (-z.1 * z.2⁻¹)
      apply mul_right_cancel₀ (pow_ne_zero 2 h2)
      calc ((-z.1 * z.2⁻¹) ^ 2 + c₂ * (-z.1 * z.2⁻¹) + c₁) * z.2 ^ 2
          = z.1 ^ 2 * (z.2⁻¹ * z.2) ^ 2 - c₂ * z.1 * z.2 * (z.2⁻¹ * z.2) + c₁ * z.2 ^ 2 := by ring
        _ = z.1 ^ 2 - c₂ * z.1 * z.2 + c₁ * z.2 ^ 2 := by rw [inv_mul_cancel₀ h2]; ring
        _ = 0 * z.2 ^ 2 := by rw [h0, zero_mul]
  let Δ := z.1 ^ 2 - c₂ * z.1 * z.2 + c₁ * z.2 ^ 2
  let zinv : ZMod p × ZMod p := ((z.1 - c₂ * z.2) * Δ⁻¹, -z.2 * Δ⁻¹)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun a => k2Act c₁ c₂ a zinv, fun a => ?_, fun a => ?_⟩
  · ext
    · calc (k2Act c₁ c₂ (k2Act c₁ c₂ a z) zinv).1
          = a.1 * (Δ * Δ⁻¹) := by dsimp only [k2Act, zinv, Δ]; ring
        _ = a.1 := by rw [mul_inv_cancel₀ hnorm, mul_one]
    · calc (k2Act c₁ c₂ (k2Act c₁ c₂ a z) zinv).2
          = a.2 * (Δ * Δ⁻¹) := by dsimp only [k2Act, zinv, Δ]; ring
        _ = a.2 := by rw [mul_inv_cancel₀ hnorm, mul_one]
  · ext
    · calc (k2Act c₁ c₂ (k2Act c₁ c₂ a zinv) z).1
          = a.1 * (Δ * Δ⁻¹) := by dsimp only [k2Act, zinv, Δ]; ring
        _ = a.1 := by rw [mul_inv_cancel₀ hnorm, mul_one]
    · calc (k2Act c₁ c₂ (k2Act c₁ c₂ a zinv) z).2
          = a.2 * (Δ * Δ⁻¹) := by dsimp only [k2Act, zinv, Δ]; ring
        _ = a.2 := by rw [mul_inv_cancel₀ hnorm, mul_one]

/-- Line-averaging Schwartz-Zippel for a nonzero quadratic `P(Z) = ∑ d r l • (Z r * Z l)`
over `𝔽_{p²}` (`q = p² ≥ 4`): at least half of all `Z ∈ (𝔽_{p²})^m` satisfy `P(Z) ≠ 0`. -/
theorem two_mul_card_k2Quad_ne_zero {p : ℕ} [Fact p.Prime] {c₁ c₂ : ZMod p}
    (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0) {m : ℕ} (d : Fin m → Fin m → ZMod p)
    (P : (Fin m → ZMod p × ZMod p) → ZMod p × ZMod p)
    (hP_def : ∀ Z, P Z = ∑ r : Fin m, ∑ l : Fin m, d r l • k2Mul c₁ c₂ (Z r) (Z l))
    (hP_ne : ∃ Z0, P Z0 ≠ 0) :
    Nat.card (Fin m → ZMod p × ZMod p) ≤
      2 * Nat.card {Z : Fin m → ZMod p × ZMod p // P Z ≠ 0} := by
  classical
  let F := ZMod p × ZMod p
  obtain ⟨Z0, hZ0⟩ := hP_ne
  -- Quadratic `a t² + b t + c = 0` with `a ≠ 0` in `K2` has at most 2 roots.
  have htwo_roots : ∀ (a b c : F), a ≠ 0 →
      Nat.card {t : F // k2Mul c₁ c₂ a (k2Mul c₁ c₂ t t) + k2Mul c₁ c₂ b t + c = 0} ≤ 2 := by
    intro a b c ha
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ Fintype.card {t : F //
        k2Mul c₁ c₂ a (k2Mul c₁ c₂ t t) + k2Mul c₁ c₂ b t + c = 0} := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨t1, t2, t3, h12, h13, h23⟩ : ∃ t1 t2 t3 : F, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
        k2Mul c₁ c₂ a (k2Mul c₁ c₂ t1 t1) + k2Mul c₁ c₂ b t1 + c = 0 ∧
        k2Mul c₁ c₂ a (k2Mul c₁ c₂ t2 t2) + k2Mul c₁ c₂ b t2 + c = 0 ∧
        k2Mul c₁ c₂ a (k2Mul c₁ c₂ t3 t3) + k2Mul c₁ c₂ b t3 + c = 0 := by
      have hsub := Fintype.two_lt_card_iff.mp h3
      obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩, hne1, hne2, hne3⟩ := hsub
      exact ⟨x1, x2, x3, fun h => hne1 (Subtype.ext h), fun h => hne2 (Subtype.ext h),
        fun h => hne3 (Subtype.ext h), hx1, hx2, hx3⟩
    rcases h23 with ⟨h23, hr1, hr2, hr3⟩
    have hdiff : ∀ x y : F,
        (k2Mul c₁ c₂ a (k2Mul c₁ c₂ x x) + k2Mul c₁ c₂ b x + c = 0) →
        (k2Mul c₁ c₂ a (k2Mul c₁ c₂ y y) + k2Mul c₁ c₂ b y + c = 0) →
        x ≠ y → k2Mul c₁ c₂ a (x + y) + b = 0 := by
      intro x y hx hy hxy
      have hsub : k2Mul c₁ c₂ (k2Mul c₁ c₂ a (x + y) + b) (x - y) = 0 := by
        have h1 : k2Mul c₁ c₂ (k2Mul c₁ c₂ a (x + y) + b) (x - y) =
            (k2Mul c₁ c₂ a (k2Mul c₁ c₂ x x) + k2Mul c₁ c₂ b x + c) -
            (k2Mul c₁ c₂ a (k2Mul c₁ c₂ y y) + k2Mul c₁ c₂ b y + c) := by
          dsimp only [F] at a b c x y ⊢
          ext <;> simp [k2Mul] <;> ring
        rw [h1, hx, hy, sub_self]
      exact ((k2Mul_eq_zero_iff hirr).mp hsub).resolve_right (sub_ne_zero.mpr hxy)
    have h12' := hdiff t1 t2 hr1 hr2 h12
    have h13' := hdiff t1 t3 hr1 hr3 h13
    have hsub : k2Mul c₁ c₂ a (t2 - t3) = 0 := by
      have h1 : k2Mul c₁ c₂ a (t2 - t3) =
          (k2Mul c₁ c₂ a (t1 + t2) + b) - (k2Mul c₁ c₂ a (t1 + t3) + b) := by
        dsimp only [F] at a b t1 t2 t3 ⊢
        ext <;> simp [k2Mul] <;> ring
      rw [h1, h12', h13', sub_self]
    exact h23 (sub_eq_zero.mp (((k2Mul_eq_zero_iff hirr).mp hsub).resolve_left ha))
  -- For each `W`, `t ↦ P(W + t * Z0)` is a quadratic with leading coeff `P Z0 ≠ 0`.
  have hline : ∀ W : Fin m → F,
      p ^ 2 - 2 ≤ Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} := by
    intro W
    let B : F := ∑ r : Fin m, ∑ l : Fin m,
      d r l • (k2Mul c₁ c₂ (W r) (Z0 l) + k2Mul c₁ c₂ (Z0 r) (W l))
    have hexp : ∀ t : F, P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) =
        k2Mul c₁ c₂ (P Z0) (k2Mul c₁ c₂ t t) + k2Mul c₁ c₂ B t + P W := by
      intro t
      rw [hP_def, hP_def, hP_def]
      have hsum_l : ∀ (S : Finset (Fin m)) (s : Fin m → F) (u : F),
          k2Mul c₁ c₂ (∑ r ∈ S, s r) u = ∑ r ∈ S, k2Mul c₁ c₂ (s r) u := fun S s u => by
        induction S using Finset.cons_induction with
        | empty => simp [k2Mul_comm, k2Mul_zero_right]
        | cons a s' ha ih => rw [Finset.sum_cons, k2Mul_add_left, ih, Finset.sum_cons]
      have hmul_c : ∀ (r l : Fin m),
          d r l • k2Mul c₁ c₂ (W r + k2Mul c₁ c₂ t (Z0 r)) (W l + k2Mul c₁ c₂ t (Z0 l)) =
          k2Mul c₁ c₂ (d r l • k2Mul c₁ c₂ (Z0 r) (Z0 l)) (k2Mul c₁ c₂ t t) +
          k2Mul c₁ c₂ (d r l • (k2Mul c₁ c₂ (W r) (Z0 l) + k2Mul c₁ c₂ (Z0 r) (W l))) t +
          d r l • k2Mul c₁ c₂ (W r) (W l) := fun r l => by
        dsimp only [F] at W t ⊢
        ext <;> simp [k2Mul] <;> ring
      simp_rw [hmul_c, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [hsum_l]; refine Finset.sum_congr rfl fun r _ => (hsum_l _ _ _).symm
      · dsimp only [B]; rw [hsum_l]; refine Finset.sum_congr rfl fun r _ => (hsum_l _ _ _).symm
    have hzero_le : Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) = 0} ≤ 2 := by
      have heq : Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) = 0} =
          Nat.card {t : F // k2Mul c₁ c₂ (P Z0) (k2Mul c₁ c₂ t t) + k2Mul c₁ c₂ B t + P W = 0} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun t => by rw [hexp t])
      rw [heq]; exact htwo_roots (P Z0) B (P W) hZ0
    have htot : Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) = 0} +
        Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} = p ^ 2 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
      change Fintype.card (ZMod p × ZMod p) = p ^ 2
      rw [Fintype.card_prod, ZMod.card, sq]
    omega
  -- Double count pairs `(W, t)` with `P (W + t * Z0) ≠ 0`.
  have hdouble : p ^ 2 * Nat.card {Z : Fin m → F // P Z ≠ 0} =
      ∑ W : Fin m → F, Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} := by
    let S := {Wt : (Fin m → F) × F // P (fun i => Wt.1 i + k2Mul c₁ c₂ Wt.2 (Z0 i)) ≠ 0}
    have h1 : Nat.card S = p ^ 2 * Nat.card {Z : Fin m → F // P Z ≠ 0} := by
      let e : S ≃ F × {Z : Fin m → F // P Z ≠ 0} :=
        { toFun := fun ⟨⟨W, t⟩, h⟩ => (t, ⟨fun i => W i + k2Mul c₁ c₂ t (Z0 i), h⟩)
          invFun := fun ⟨t, ⟨Z, h⟩⟩ =>
            ⟨(fun i => Z i - k2Mul c₁ c₂ t (Z0 i), t), by
              simpa [sub_add_cancel] using h⟩
          left_inv := fun ⟨⟨W, t⟩, _⟩ => Subtype.ext (Prod.ext (funext fun i => by simp) rfl)
          right_inv := fun ⟨t, ⟨Z, _⟩⟩ => Prod.ext rfl (Subtype.ext (funext fun i => by simp)) }
      rw [Nat.card_congr e, Nat.card_prod]
      congr 1; rw [Nat.card_prod, Nat.card_zmod, sq]
    have h2 : Nat.card S = ∑ W : Fin m → F,
        Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} := by
      let e : S ≃ Σ W : Fin m → F, {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} :=
        { toFun := fun ⟨⟨W, t⟩, h⟩ => ⟨W, ⟨t, h⟩⟩
          invFun := fun ⟨W, ⟨t, h⟩⟩ => ⟨(W, t), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun W _ =>
        (Nat.card_eq_fintype_card (α := {t : F //
          P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0})).symm
    exact h1.symm.trans h2
  have hlb : (p ^ 2 - 2) * Nat.card (Fin m → F) ≤
      p ^ 2 * Nat.card {Z : Fin m → F // P Z ≠ 0} := by
    rw [hdouble]
    calc (p ^ 2 - 2) * Nat.card (Fin m → F)
        = ∑ _W : Fin m → F, (p ^ 2 - 2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
      _ ≤ ∑ W : Fin m → F, Nat.card {t : F // P (fun i => W i + k2Mul c₁ c₂ t (Z0 i)) ≠ 0} :=
            Finset.sum_le_sum fun W _ => hline W
  have hp2 : 4 ≤ p ^ 2 := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  have hkey : p ^ 2 * Nat.card (Fin m → F) ≤
      p ^ 2 * (2 * Nat.card {Z : Fin m → F // P Z ≠ 0}) := by
    calc p ^ 2 * Nat.card (Fin m → F)
        ≤ (2 * (p ^ 2 - 2)) * Nat.card (Fin m → F) := by
            apply Nat.mul_le_mul_right; omega
      _ = 2 * ((p ^ 2 - 2) * Nat.card (Fin m → F)) := by ring
      _ ≤ 2 * (p ^ 2 * Nat.card {Z : Fin m → F // P Z ≠ 0}) := Nat.mul_le_mul_left 2 hlb
      _ = p ^ 2 * (2 * Nat.card {Z : Fin m → F // P Z ≠ 0}) := by ring
  exact Nat.le_of_mul_le_mul_left hkey (by omega)

/-- Irreducible-quadratic `h = 2` density bound: `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`! -/
private theorem absorbAlg_density_h2_irred {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W)
    (e₁ e₂ : V) (hV_compl : IsCompl (Submodule.span (ZMod p) ({e₁, e₂} : Set V)) alg.actionKer)
    (hind : ∀ x y : ZMod p, x • e₁ + y • e₂ ∈ alg.actionKer → x = 0 ∧ y = 0)
    (c₁ c₂ : ZMod p) (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    (D_lin : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (A : alg.actionKer →ₗ[ZMod p] (ZMod p × ZMod p))
    (hA_surj : Function.Surjective A)
    (hΓβ_K : ∀ (x1 y1 x2 y2 : ZMod p) (u : alg.actionKer),
      D_lin (alg.Γ (x2 • e₁ + y2 • e₂) (alg.β (x1 • e₁ + y1 • e₂) u.1)) =
        k2Act c₁ c₂ (A u) (k2Mul c₁ c₂ (x1, y1) (x2, y2)))
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  let K := alg.actionKer
  let F := ZMod p × ZMod p
  let P : Fin m → (Fin m → F) → F := fun s Z =>
    ∑ r : Fin m, ∑ l : Fin m, (c r s l - c s r l) • k2Mul c₁ c₂ (Z r) (Z l)
  by_cases hP_all : ∀ s : Fin m, ∀ Z : Fin m → F, P s Z = 0
  · -- Restricting `Z_i = (a_i, 0)` shows every `Q_s(a) = 0`, so Lemma N12a gives `p ^ 2 ≤ p ^ 5`!
    have hQ : ∀ (s : Fin m) (a : Fin m → ZMod p),
        ∑ r : Fin m, ∑ l : Fin m, (c r s l - c s r l) * a r * a l = 0 := fun s a => by
      have h0 := congrArg Prod.fst (hP_all s fun i => (a i, 0))
      dsimp only [P, F] at h0
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, k2Mul, mul_zero, sub_zero,
        Prod.fst_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
    exact (absorbAlg_density_of_vanishing_Q alg α ι b c hQ).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide)))
  · -- Some `P s₀` is nonzero: Schwartz-Zippel gives density ≥ 1/2, and `A : K → F` surjects!
    push Not at hP_all
    obtain ⟨s₀, Z0, hZ0⟩ := hP_all
    have hSZ := two_mul_card_k2Quad_ne_zero hirr (fun r l => c r s₀ l - c s₀ r l) (P s₀)
      (fun _ => rfl) ⟨Z0, hZ0⟩
    -- Bijection `F × K ≃ V` sending `((x, y), u) ↦ x • e₁ + y • e₂ + u.1`.
    let eV : F × K ≃ V := Equiv.ofBijective (fun fu => fu.1.1 • e₁ + fu.1.2 • e₂ + fu.2.1) (by
      constructor
      · rintro ⟨⟨x1, y1⟩, u1⟩ ⟨⟨x2, y2⟩, u2⟩ h
        dsimp only at h
        have hm : (x1 - x2) • e₁ + (y1 - y2) • e₂ ∈ K := by
          have heq : (x1 - x2) • e₁ + (y1 - y2) • e₂ = u2.1 - u1.1 := by
            simp only [sub_smul]
            calc (x1 • e₁ - x2 • e₁) + (y1 • e₂ - y2 • e₂)
                = (x1 • e₁ + y1 • e₂ + u1.1) - (x2 • e₁ + y2 • e₂ + u2.1) + (u2.1 - u1.1) := by
                    abel
              _ = u2.1 - u1.1 := by rw [h]; abel
          rw [heq]; exact K.sub_mem u2.2 u1.2
        obtain ⟨hx, hy⟩ := hind _ _ hm
        have hx' : x1 = x2 := sub_eq_zero.mp hx
        have hy' : y1 = y2 := sub_eq_zero.mp hy
        subst hx'; subst hy'
        have hu : u1.1 = u2.1 := add_left_cancel h
        exact Prod.ext rfl (Subtype.ext hu)
      · intro v
        have hv : v ∈ Submodule.span (ZMod p) ({e₁, e₂} : Set V) ⊔ K := by
          rw [hV_compl.codisjoint.eq_top]; trivial
        obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        rw [Submodule.mem_span_pair] at he; obtain ⟨x, y, rfl⟩ := he
        exact ⟨((x, y), ⟨k, hk⟩), rfl⟩)
    -- Split `evalAbsorb` into `(Z, x, u_{≠ s₀})`-part plus `k2Act (A u_{s₀}) (P s₀ Z)`.
    have hsplit : ∀ (x : X) (Z : Fin m → F) (u : Fin m → K),
        D_lin (evalAbsorb alg α ι b c x (fun i => eV (Z i, u i))) =
        D_lin (evalAbsorb alg α ι b c x (fun i => eV (Z i, Function.update u s₀ 0 i))) +
          k2Act c₁ c₂ (A (u s₀)) (P s₀ Z) := by
      intro x Z u
      let z0 : Fin m → V := fun i => (Z i).1 • e₁ + (Z i).2 • e₂
      have hlin_u : ∀ (u' : Fin m → K),
          alg.Γ (∑ i : Fin m, b i • eV (Z i, u' i)) (ι x) =
          alg.Γ (∑ i : Fin m, b i • z0 i) (ι x) := fun u' => by
        have h1 : (∑ i : Fin m, b i • eV (Z i, u' i)) - (∑ i : Fin m, b i • z0 i) ∈ K := by
          rw [← Finset.sum_sub_distrib]
          refine K.sum_mem fun i _ => ?_
          have : b i • eV (Z i, u' i) - b i • z0 i = b i • (u' i).1 := by
            change b i • (z0 i + (u' i).1) - b i • z0 i = b i • (u' i).1
            rw [smul_add]; abel
          rw [this]; exact K.smul_mem _ (u' i).2
        have h0 := LinearMap.mem_ker.mp h1
        rw [map_sub, sub_eq_zero] at h0; rw [h0]
      have htri_u : ∀ (u' : Fin m → K),
          D_lin (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
            c r l s • alg.Γ (eV (Z s, u' s)) (alg.β (eV (Z r, u' r)) (eV (Z l, u' l)))) =
          D_lin (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
            c r l s • alg.Γ (z0 s) (alg.β (z0 r) (z0 l))) +
          ∑ s : Fin m, k2Act c₁ c₂ (A (u' s)) (P s Z) := by
        intro u'
        have hterm : ∀ r l s : Fin m,
            D_lin (c r l s • alg.Γ (eV (Z s, u' s)) (alg.β (eV (Z r, u' r)) (eV (Z l, u' l)))) =
            D_lin (c r l s • alg.Γ (z0 s) (alg.β (z0 r) (z0 l))) +
            c r l s • k2Act c₁ c₂ (A (u' l)) (k2Mul c₁ c₂ (Z r) (Z s)) -
            c r l s • k2Act c₁ c₂ (A (u' r)) (k2Mul c₁ c₂ (Z l) (Z s)) := fun r l s => by
          change D_lin (c r l s • alg.Γ (z0 s + (u' s).1)
            (alg.β (z0 r + (u' r).1) (z0 l + (u' l).1))) = _
          have hΓs : alg.Γ (z0 s + (u' s).1) = alg.Γ (z0 s) := by
            rw [map_add, LinearMap.mem_ker.mp (u' s).2, add_zero]
          have hβ : alg.β (z0 r + (u' r).1) (z0 l + (u' l).1) =
              alg.β (z0 r) (z0 l) + alg.β (z0 r) (u' l).1 - alg.β (z0 l) (u' r).1 := by
            calc alg.β (z0 r + (u' r).1) (z0 l + (u' l).1)
                = alg.β (z0 r) (z0 l + (u' l).1) + alg.β (u' r).1 (z0 l + (u' l).1) := by
                    rw [map_add alg.β, LinearMap.add_apply]
              _ = (alg.β (z0 r) (z0 l) + alg.β (z0 r) (u' l).1) +
                    (alg.β (u' r).1 (z0 l) + alg.β (u' r).1 (u' l).1) := by
                    rw [map_add (alg.β (z0 r)), map_add (alg.β (u' r).1)]
              _ = alg.β (z0 r) (z0 l) + alg.β (z0 r) (u' l).1 - alg.β (z0 l) (u' r).1 := by
                    rw [alg.β_actionKer_eq_zero (u' r).2 (u' l).2, add_zero,
                      alg.β_skew (u' r).1 (z0 l), sub_eq_add_neg]
          rw [hΓs, hβ, map_sub, map_add, smul_sub, smul_add, map_sub, map_add,
            map_smul D_lin, map_smul D_lin, map_smul D_lin,
            show D_lin (alg.Γ (z0 s) (alg.β (z0 r) (u' l).1)) =
              k2Act c₁ c₂ (A (u' l)) (k2Mul c₁ c₂ (Z r) (Z s)) from
              hΓβ_K (Z r).1 (Z r).2 (Z s).1 (Z s).2 (u' l),
            show D_lin (alg.Γ (z0 s) (alg.β (z0 l) (u' r).1)) =
              k2Act c₁ c₂ (A (u' r)) (k2Mul c₁ c₂ (Z l) (Z s)) from
              hΓβ_K (Z l).1 (Z l).2 (Z s).1 (Z s).2 (u' r)]
        rw [map_sum]; simp_rw [map_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [add_sub_assoc]; congr 1
        have hact_lin : ∀ (a z1 z2 : ZMod p × ZMod p),
            k2Act c₁ c₂ a (z1 + z2) = k2Act c₁ c₂ a z1 + k2Act c₁ c₂ a z2 := fun _ _ _ => by
          ext <;> simp [k2Act] <;> ring
        have hact_smul : ∀ (a : ZMod p × ZMod p) (r : ZMod p) (z : ZMod p × ZMod p),
            k2Act c₁ c₂ a (r • z) = r • k2Act c₁ c₂ a z := fun _ _ _ => by
          ext <;> simp [k2Act] <;> ring
        have hact_sum : ∀ (S : Finset (Fin m)) (a : ZMod p × ZMod p)
            (g : Fin m → ZMod p × ZMod p),
            k2Act c₁ c₂ a (∑ i ∈ S, g i) = ∑ i ∈ S, k2Act c₁ c₂ a (g i) := by
          intro S a g
          induction S using Finset.cons_induction with
          | empty => ext <;> simp [k2Act]
          | cons x s' hx ih => rw [Finset.sum_cons, hact_lin, ih, Finset.sum_cons]
        have h1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
              c r l s • k2Act c₁ c₂ (A (u' l)) (k2Mul c₁ c₂ (Z r) (Z s))) =
            ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m,
              c r s l • k2Act c₁ c₂ (A (u' s)) (k2Mul c₁ c₂ (Z r) (Z l)) := Finset.sum_comm
        have h2 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
              c r l s • k2Act c₁ c₂ (A (u' r)) (k2Mul c₁ c₂ (Z l) (Z s))) =
            ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m,
              c s r l • k2Act c₁ c₂ (A (u' s)) (k2Mul c₁ c₂ (Z r) (Z l)) := rfl
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [P, F]
        rw [hact_sum Finset.univ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hact_sum Finset.univ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hact_smul, sub_smul]
      unfold evalAbsorb
      rw [map_add, map_add, map_add, map_add, hlin_u u, hlin_u (Function.update u s₀ 0),
        htri_u u, htri_u (Function.update u s₀ 0)]
      have hsum_upd : (∑ s : Fin m, k2Act c₁ c₂ (A (u s)) (P s Z)) =
          (∑ s : Fin m, k2Act c₁ c₂ (A (Function.update u s₀ 0 s)) (P s Z)) +
            k2Act c₁ c₂ (A (u s₀)) (P s₀ Z) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
        have h0 : k2Act c₁ c₂ (A (Function.update u s₀ 0 s₀)) (P s₀ Z) = 0 := by
          rw [Function.update_self, map_zero]; ext <;> simp [k2Act]
        have hrest : (∑ s ∈ Finset.univ.erase s₀,
            k2Act c₁ c₂ (A (Function.update u s₀ 0 s)) (P s Z)) =
            ∑ s ∈ Finset.univ.erase s₀, k2Act c₁ c₂ (A (u s)) (P s Z) :=
          Finset.sum_congr rfl fun s hs => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
        rw [h0, zero_add, hrest, add_comm]
      rw [hsum_upd]; abel
    -- For each fixed `(x, Z, u')` with `P s₀ Z ≠ 0`, `u_{s₀} ↦ evalAbsorb` hits `0` with
    -- exact probability `p⁻²` (`|K| = p² * #{u_{s₀} | eval = 0}`).
    have hfiber : ∀ (x : X) (Z : Fin m → F) (u' : {i : Fin m // i ≠ s₀} → K),
        P s₀ Z ≠ 0 →
        Nat.card K = p ^ 2 * Nat.card {u0 : K //
          evalAbsorb alg α ι b c x
            (fun i => eV (Z i, if h : i = s₀ then u0 else u' ⟨i, h⟩)) = 0} := by
      intro x Z u' hPZ
      let uBase : Fin m → K := fun i => if h : i = s₀ then 0 else u' ⟨i, h⟩
      let target : F := -D_lin (evalAbsorb alg α ι b c x (fun i => eV (Z i, uBase i)))
      let ψ : K →ₗ[ZMod p] (ZMod p × ZMod p) :=
        { toFun := fun u0 => k2Act c₁ c₂ (A u0) (P s₀ Z)
          map_add' := fun a b => by rw [map_add]; ext <;> simp [k2Act] <;> ring
          map_smul' := fun r a => by rw [map_smul]; ext <;> simp [k2Act] <;> ring }
      have hψ_surj : Function.Surjective ψ := fun y => by
        obtain ⟨a, ha⟩ := (k2Act_bijective hirr hPZ).2 y
        dsimp only at ha
        obtain ⟨u0, hu0⟩ := hA_surj a
        exact ⟨u0, by change k2Act c₁ c₂ (A u0) (P s₀ Z) = y; rw [hu0, ha]⟩
      obtain ⟨u_part, hu_part⟩ := hψ_surj target
      have hiff : ∀ u0 : K,
          evalAbsorb alg α ι b c x
            (fun i => eV (Z i, if h : i = s₀ then u0 else u' ⟨i, h⟩)) = 0 ↔
          u0 - u_part ∈ LinearMap.ker ψ := fun u0 => by
        let uFull : Fin m → K := fun i => if h : i = s₀ then u0 else u' ⟨i, h⟩
        have hupd : Function.update uFull s₀ 0 = uBase := funext fun i => by
          by_cases h : i = s₀
          · subst h; simp [uBase]
          · simp [uFull, uBase, h]
        have hs0 : uFull s₀ = u0 := by simp [uFull]
        constructor
        · intro h0
          have h1 := hsplit x Z uFull
          rw [h0, map_zero, hupd, hs0] at h1
          rw [LinearMap.mem_ker, map_sub, hu_part, sub_eq_zero]
          exact eq_neg_of_add_eq_zero_right h1.symm
        · intro hker
          have hψ0 : ψ u0 = target := sub_eq_zero.mp (by rwa [LinearMap.mem_ker, map_sub,
            hu_part] at hker)
          have h1 := hsplit x Z uFull
          rw [hupd, hs0] at h1
          have h2 : D_lin (evalAbsorb alg α ι b c x (fun i => eV (Z i, uFull i))) = 0 := by
            rw [h1]
            change D_lin (evalAbsorb alg α ι b c x (fun i => eV (Z i, uBase i))) + ψ u0 = 0
            rw [hψ0]; dsimp only [target]; abel
          exact D_lin.injective (h2.trans (map_zero D_lin).symm)
      have hcard_eq : Nat.card {u0 : K //
          evalAbsorb alg α ι b c x
            (fun i => eV (Z i, if h : i = s₀ then u0 else u' ⟨i, h⟩)) = 0} =
          Nat.card (LinearMap.ker ψ) := by
        refine Nat.card_congr ?_
        exact
          { toFun := fun u0 => ⟨u0.1 - u_part, (hiff u0.1).mp u0.2⟩
            invFun := fun k => ⟨k.1 + u_part, (hiff (k.1 + u_part)).mpr (by simp [k.2])⟩
            left_inv := fun u0 => Subtype.ext (sub_add_cancel _ _)
            right_inv := fun k => Subtype.ext (add_sub_cancel_right _ _) }
      rw [hcard_eq]
      have hquot : Nat.card (K ⧸ LinearMap.ker ψ) = p ^ 2 := by
        have he := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
        rw [Nat.card_congr he.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
      rw [← hquot,
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := K),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := K ⧸ LinearMap.ker ψ),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker ψ),
        Nat.card_zmod, ← pow_add, Submodule.finrank_quotient_add_finrank]
    -- Reassemble over `X × (Fin m → F) × ({i // i ≠ s₀} → K) × K`.
    let Krest := {i : Fin m // i ≠ s₀} → K
    let eAll : (X × (Fin m → F) × Krest) × K ≃ X × (Fin m → V) :=
      { toFun := fun ⟨⟨x, Z, u'⟩, u0⟩ =>
          (x, fun i => eV (Z i, if h : i = s₀ then u0 else u' ⟨i, h⟩))
        invFun := fun ⟨x, z⟩ =>
          ((x, fun i => (eV.symm (z i)).1, fun i => (eV.symm (z i.1)).2), (eV.symm (z s₀)).2)
        left_inv := fun ⟨⟨x, Z, u'⟩, u0⟩ => by
          refine Prod.ext (Prod.ext rfl
            (Prod.ext (funext fun i => ?_) (funext fun ⟨i, hi⟩ => ?_))) ?_
          · simp [eV.symm_apply_apply]
          · simp [eV.symm_apply_apply, hi]
          · simp [eV.symm_apply_apply]
        right_inv := fun ⟨x, z⟩ => Prod.ext rfl (funext fun i => by
          by_cases h : i = s₀
          · subst h; simp [eV.apply_symm_apply]
          · simp [h, eV.apply_symm_apply]) }
    have hsum_ge : Nat.card X * Nat.card {Z : Fin m → F // P s₀ Z ≠ 0} *
        Nat.card Krest * Nat.card K ≤
        p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
      let Good := X × {Z : Fin m → F // P s₀ Z ≠ 0} × Krest
      let inj : (Σ g : Good, {u0 : K // evalAbsorb alg α ι b c g.1
          (fun i => eV (g.2.1.1 i, if h : i = s₀ then u0 else g.2.2 ⟨i, h⟩)) = 0}) →
          {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
        fun ⟨⟨x, Z, u'⟩, ⟨u0, h0⟩⟩ => ⟨eAll ((x, Z.1, u'), u0), h0⟩
      have hinj : Function.Injective inj := by
        rintro ⟨⟨x1, Z1, u1'⟩, ⟨u1, _⟩⟩ ⟨⟨x2, Z2, u2'⟩, ⟨u2, _⟩⟩ h
        have h' := eAll.injective (Subtype.mk.inj h)
        have h1 := Prod.mk.inj h'
        have h2 := Prod.mk.inj h1.1
        have h3 := Prod.mk.inj h2.2
        have hx : x1 = x2 := h2.1
        have hZ : Z1 = Z2 := Subtype.ext h3.1
        have hu' : u1' = u2' := h3.2
        have hu0 : u1 = u2 := h1.2
        subst hx; subst hZ; subst hu'; subst hu0; rfl
      have hle_sig := Nat.card_le_card_of_injective inj hinj
      have hcard_sig : p ^ 2 * Nat.card (Σ g : Good, {u0 : K // evalAbsorb alg α ι b c g.1
          (fun i => eV (g.2.1.1 i, if h : i = s₀ then u0 else g.2.2 ⟨i, h⟩)) = 0}) =
          Nat.card Good * Nat.card K := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
        calc ∑ g : Good, p ^ 2 * Fintype.card {u0 : K // evalAbsorb alg α ι b c g.1
                (fun i => eV (g.2.1.1 i, if h : i = s₀ then u0 else g.2.2 ⟨i, h⟩)) = 0}
            = ∑ _g : Good, Nat.card K := Finset.sum_congr rfl fun g _ => by
                rw [← Nat.card_eq_fintype_card, ← hfiber g.1 g.2.1.1 g.2.2 g.2.1.2]
          _ = Nat.card Good * Nat.card K := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
                  ← Nat.card_eq_fintype_card (α := Good)]
      calc Nat.card X * Nat.card {Z : Fin m → F // P s₀ Z ≠ 0} * Nat.card Krest * Nat.card K
          = Nat.card Good * Nat.card K := by
              simp only [Good, Nat.card_prod]; ring
        _ = p ^ 2 * Nat.card (Σ g : Good, {u0 : K // evalAbsorb alg α ι b c g.1
              (fun i => eV (g.2.1.1 i, if h : i = s₀ then u0 else g.2.2 ⟨i, h⟩)) = 0}) :=
              hcard_sig.symm
        _ ≤ p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
              Nat.mul_le_mul_left _ hle_sig
    have h2p2 : 2 * p ^ 2 ≤ p ^ 5 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h1 : 2 ≤ p ^ 3 := by nlinarith
      calc 2 * p ^ 2 ≤ p ^ 3 * p ^ 2 := Nat.mul_le_mul_right _ h1
        _ = p ^ 5 := by ring
    calc Nat.card (X × (Fin m → V))
        = Nat.card X * Nat.card (Fin m → F) * Nat.card Krest * Nat.card K := by
            rw [← Nat.card_congr eAll]; simp only [Nat.card_prod]; ring
      _ ≤ Nat.card X * (2 * Nat.card {Z : Fin m → F // P s₀ Z ≠ 0}) *
            Nat.card Krest * Nat.card K := by
            gcongr
      _ = 2 * (Nat.card X * Nat.card {Z : Fin m → F // P s₀ Z ≠ 0} *
            Nat.card Krest * Nat.card K) := by ring
      _ ≤ 2 * (p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) :=
            Nat.mul_le_mul_left 2 hsum_ge
      _ = (2 * p ^ 2) * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            by ring
      _ ≤ p ^ 5 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            Nat.mul_le_mul_right _ h2p2

/-- Normalized second half of `h = 2` (`dim W = 3`, `∀ χ ≠ 0, d(χ) = 2`): given canonical
basis `e₁, e₂` of a complement to `K` and basis `w1, w2, w3` of `W` with `D(Γ e₁) = (μ1, μ2)`
and `D(Γ e₂) = (μ2, μ3)`, closes Eq. (R13.1) of the appendix with `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
private theorem absorbAlg_density_of_conjRank_two_norm {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (e₁ e₂ : V) (hE2_compl : IsCompl (Submodule.span (ZMod p) ({e₁, e₂} : Set V)) alg.actionKer)
    (hind_e : ∀ x y : ZMod p, x • e₁ + y • e₂ ∈ alg.actionKer → x = 0 ∧ y = 0)
    (D_lin : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (d1 d2 : ZMod p × ZMod p) (hD_d1 : D_lin d1 = (1, 0)) (hD_d2 : D_lin d2 = (0, 1))
    (μ1 μ2 μ3 : W →ₗ[ZMod p] ZMod p)
    (hD_M1 : ∀ w : W, D_lin (alg.Γ e₁ w) = (μ1 w, μ2 w))
    (hD_M2 : ∀ w : W, D_lin (alg.Γ e₂ w) = (μ2 w, μ3 w))
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  let K := alg.actionKer
  let a1 : K →ₗ[ZMod p] ZMod p := μ1.comp ((alg.β e₁).comp K.subtype)
  let a2 : K →ₗ[ZMod p] ZMod p := μ2.comp ((alg.β e₁).comp K.subtype)
  let a3 : K →ₗ[ZMod p] ZMod p := μ3.comp ((alg.β e₁).comp K.subtype)
  let a4 : K →ₗ[ZMod p] ZMod p := μ3.comp ((alg.β e₂).comp K.subtype)
  have hβ2_eq : ∀ u : K, μ1 (alg.β e₂ u.1) = a2 u ∧ μ2 (alg.β e₂ u.1) = a3 u := fun u => by
    have hjac := congrArg D_lin (alg.Γ_jacobi e₁ e₂ u.1)
    rw [LinearMap.mem_ker.mp u.2, LinearMap.zero_apply, zero_add, alg.β_skew u.1 e₁, map_neg,
      map_add, map_neg, map_zero, hD_M1, hD_M2] at hjac
    have hfst := congrArg Prod.fst hjac
    have hsnd := congrArg Prod.snd hjac
    simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_zero,
      Prod.snd_add, Prod.snd_neg, Prod.snd_zero] at hfst hsnd
    exact ⟨sub_eq_zero.mp (by rwa [sub_eq_add_neg]),
      sub_eq_zero.mp (by rwa [sub_eq_add_neg])⟩
  let U₀ : Submodule (ZMod p) W :=
    LinearMap.range ((alg.β e₁).comp K.subtype) ⊔ LinearMap.range ((alg.β e₂).comp K.subtype)
  have of_split1 : PartialSplit alg 1 → Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := fun hs =>
    absorbAlg_density_of_partial_split alg hs α ι b c
  by_cases hmem : alg.β e₁ e₂ ∈ U₀
  · obtain ⟨w1', hw1', w2', hw2', hw_eq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨v₂, hv₂⟩ := hw1'; obtain ⟨v₁, hv₁⟩ := hw2'
    let e₁' : V := e₁ + v₁.1; let e₂' : V := e₂ - v₂.1
    let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₁', e₂'}
    have hβ12' : alg.β e₁' e₂' = 0 := by
      dsimp only [e₁', e₂']
      rw [map_add alg.β, LinearMap.add_apply, map_sub, map_sub, alg.β_actionKer_eq_zero v₁.2 v₂.2,
        sub_zero, alg.β_skew v₁.1 e₂]
      have h1 : alg.β e₁ v₂.1 = w1' := hv₂; have h2 : alg.β e₂ v₁.1 = w2' := hv₁
      rw [h1, h2, ← hw_eq]; abel
    have hcompl : IsCompl T₀ K := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]; intro v hvT hvK
        rw [Submodule.mem_span_pair] at hvT; obtain ⟨x, y, rfl⟩ := hvT
        have hm : x • e₁ + y • e₂ ∈ K := by
          have heq : x • e₁ + y • e₂ = (x • e₁' + y • e₂') - (x • v₁.1 - y • v₂.1) := by
            dsimp only [e₁', e₂']; rw [smul_add, smul_sub]; abel
          rw [heq]; exact K.sub_mem hvK (K.sub_mem (K.smul_mem _ v₁.2) (K.smul_mem _ v₂.2))
        obtain ⟨rfl, rfl⟩ := hind_e x y hm; simp
      · rw [codisjoint_iff, eq_top_iff]; intro v _
        have hv : v ∈ Submodule.span (ZMod p) ({e₁, e₂} : Set V) ⊔ K := by
          rw [hE2_compl.codisjoint.eq_top]; trivial
        obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        rw [Submodule.mem_span_pair] at he; obtain ⟨x, y, rfl⟩ := he
        have heq : (x • e₁ + y • e₂) + k = (x • e₁' + y • e₂') + (k - x • v₁.1 + y • v₂.1) := by
          dsimp only [e₁', e₂']; rw [smul_add, smul_sub]; abel
        rw [heq]
        exact Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨x, y, rfl⟩)
          (K.add_mem (K.sub_mem hk (K.smul_mem _ v₁.2)) (K.smul_mem _ v₂.2))
    have hps2 : PartialSplit alg 2 := ⟨T₀, K, hcompl, fun a ha b hb _ _ => by
        rw [Submodule.mem_span_pair] at ha hb
        obtain ⟨x1, y1, rfl⟩ := ha; obtain ⟨x2, y2, rfl⟩ := hb
        have hβ0 : alg.β (x1 • e₁' + y1 • e₂') (x2 • e₁' + y2 • e₂') = 0 := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, alg.β_self,
            hβ12', alg.β_skew e₂' e₁', neg_zero, smul_zero, add_zero]
        rw [hβ0, map_zero],
      Or.inr (Or.inr ⟨rfl, fun a ha b hb _ _ => by rw [alg.β_actionKer_eq_zero ha hb, map_zero]⟩)⟩
    exact (absorbAlg_density_of_partial_split alg hps2 α ι b c).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide)))
  · have hU₀_lt : Module.finrank (ZMod p) U₀ ≤ 2 := by
      by_contra hgt
      have htop : U₀ = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le U₀) (by omega))
      exact hmem (htop ▸ Submodule.mem_top)
    have hex_k : ∃ k1 k2 k3 : ZMod p, (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0) ∧
        ∀ u : K, k1 * a1 u + k2 * a2 u + k3 * a3 u = 0 ∧
          k1 * a2 u + k2 * a3 u + k3 * a4 u = 0 := by
      let ev : (Fin 3 → ZMod p) →ₗ[ZMod p] (U₀ →ₗ[ZMod p] ZMod p) :=
        { toFun := fun k => (k 0 • μ1 + k 1 • μ2 + k 2 • μ3).comp U₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp; ring
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp; ring }
      have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker ev) := by
        have h1 := finrank_range_add_ker_n8 ev
        have h2 : Module.finrank (ZMod p) (LinearMap.range ev) ≤ 2 :=
          (Submodule.finrank_le _).trans (by
            rw [finrank_linearMap_eq_n8, Module.finrank_self, mul_one]; exact hU₀_lt)
        have h3 : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
        omega
      have hex : ∃ k : Fin 3 → ZMod p, k ≠ 0 ∧ ev k = 0 := by
        by_contra hall; push Not at hall
        have hb : LinearMap.ker ev = ⊥ := eq_bot_iff.mpr fun k hk => by
          by_contra hne; exact hall k hne (LinearMap.mem_ker.mp hk)
        rw [hb, finrank_bot] at hker_pos; omega
      obtain ⟨k, hk_ne, hk0⟩ := hex
      have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
        by_contra h0; push Not at h0; exact hk_ne (funext fun i => by fin_cases i <;> tauto)
      refine ⟨k 0, k 1, k 2, hne, fun u => ⟨?_, ?_⟩⟩
      · have := LinearMap.congr_fun hk0 ⟨alg.β e₁ u.1, Submodule.mem_sup_left ⟨u, rfl⟩⟩
        simpa [ev, a1, a2, a3] using this
      · have := LinearMap.congr_fun hk0 ⟨alg.β e₂ u.1, Submodule.mem_sup_right ⟨u, rfl⟩⟩
        simpa [ev, (hβ2_eq u).1, (hβ2_eq u).2, a4] using this
    obtain ⟨k1, k2, k3, hk_ne, hk_rel⟩ := hex_k
    have mk_line_split : ∀ (t1 t2 s1 s2 l1 l2 : ZMod p),
        t1 * s2 - t2 * s1 ≠ 0 → (l1 ≠ 0 ∨ l2 ≠ 0) →
        (∀ u : K,
          l1 * (D_lin (alg.Γ (s1 • e₁ + s2 • e₂) (alg.β (s1 • e₁ + s2 • e₂) u.1))).1 +
          l2 * (D_lin (alg.Γ (s1 • e₁ + s2 • e₂) (alg.β (s1 • e₁ + s2 • e₂) u.1))).2 = 0) →
        PartialSplit alg 1 := by
      intro t1 t2 s1 s2 l1 l2 hdet hl_ne hkill
      let vT : V := t1 • e₁ + t2 • e₂
      let vS : V := s1 • e₁ + s2 • e₂
      let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {vT}
      let S₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {vS} ⊔ K
      let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
        (l1 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) +
          l2 • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp D_lin.toLinearMap
      have hχ_ne : χ ≠ 0 := fun h0 => by
        have h1 : l1 = 0 := by
          have := LinearMap.congr_fun h0 d1; simpa [χ, hD_d1] using this
        have h2 : l2 = 0 := by
          have := LinearMap.congr_fun h0 d2; simpa [χ, hD_d2] using this
        exact hl_ne.elim (fun h => h h1) (fun h => h h2)
      have hcompl : IsCompl T₀ S₀ := by
        refine ⟨?_, ?_⟩
        · rw [Submodule.disjoint_def]; intro v hvT hvS
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvT
          obtain ⟨s, hs, k, hk, heq⟩ := Submodule.mem_sup.mp hvS
          obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hs
          have hm : (r * t1 - q * s1) • e₁ + (r * t2 - q * s2) • e₂ ∈ K := by
            have h1 : (r * t1 - q * s1) • e₁ + (r * t2 - q * s2) • e₂ = k := by
              have h' : r • (t1 • e₁ + t2 • e₂) = q • (s1 • e₁ + s2 • e₂) + k := heq.symm
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h'
              simp only [sub_smul]
              calc _ = ((r * t1) • e₁ + (r * t2) • e₂) - ((q * s1) • e₁ + (q * s2) • e₂) := by
                    abel
                _ = k := by rw [h']; abel
            rw [h1]; exact hk
          obtain ⟨h1, h2⟩ := hind_e _ _ hm
          have hr : r * (t1 * s2 - t2 * s1) = 0 := by linear_combination s2 * h1 - s1 * h2
          rw [(mul_eq_zero.mp hr).resolve_right hdet, zero_smul]
        · rw [codisjoint_iff, eq_top_iff]; intro v _
          have hv : v ∈ Submodule.span (ZMod p) ({e₁, e₂} : Set V) ⊔ K := by
            rw [hE2_compl.codisjoint.eq_top]; trivial
          obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
          rw [Submodule.mem_span_pair] at he; obtain ⟨x, y, rfl⟩ := he
          let Δ := t1 * s2 - t2 * s1
          let r := (x * s2 - y * s1) * Δ⁻¹
          let q := (-x * t2 + y * t1) * Δ⁻¹
          have hx : r * t1 + q * s1 = x := by
            calc _ = x * (Δ * Δ⁻¹) := by dsimp only [r, q, Δ]; ring
              _ = x := by rw [mul_inv_cancel₀ hdet, mul_one]
          have hy : r * t2 + q * s2 = y := by
            calc _ = y * (Δ * Δ⁻¹) := by dsimp only [r, q, Δ]; ring
              _ = y := by rw [mul_inv_cancel₀ hdet, mul_one]
          have heq : x • e₁ + y • e₂ + k = r • vT + (q • vS + k) := by
            dsimp only [vT, vS]; rw [← hx, ← hy]
            simp only [add_smul, smul_add, smul_smul]; abel
          rw [heq]
          exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
            (Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨q, rfl⟩) hk)
      refine ⟨T₀, S₀, hcompl, fun a ha b hb _ _ => ?_,
        Or.inr (Or.inl ⟨rfl, χ, hχ_ne, fun a ha b hb d hd => ?_⟩)⟩
      · obtain ⟨r1, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨r2, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [map_smul alg.β, LinearMap.smul_apply, map_smul (alg.β vT), alg.β_self,
          smul_zero, smul_zero, map_zero]
      · obtain ⟨sa, hsa, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨sb, hsb, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
        obtain ⟨sd, hsd, kd, hkd, rfl⟩ := Submodule.mem_sup.mp hd
        obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp hsa
        obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hsb
        obtain ⟨rd, rfl⟩ := Submodule.mem_span_singleton.mp hsd
        rw [map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hkd, LinearMap.zero_apply,
          add_zero, map_smul alg.Γ, LinearMap.smul_apply, map_smul χ]
        have hβ_exp : alg.β (ra • vS + ka) (rb • vS + kb) =
            ra • alg.β vS kb - rb • alg.β vS ka := by
          rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, map_smul alg.β,
            LinearMap.smul_apply, map_smul (alg.β vS), alg.β_self, smul_zero, smul_zero, zero_add,
            map_smul, LinearMap.smul_apply, alg.β_skew ka vS, alg.β_actionKer_eq_zero hka hkb,
            add_zero, smul_neg, sub_eq_add_neg]
        rw [hβ_exp, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
        have h1 : χ (alg.Γ vS (alg.β vS kb)) = 0 := by
          change l1 * (D_lin (alg.Γ vS (alg.β vS kb))).1 +
            l2 * (D_lin (alg.Γ vS (alg.β vS kb))).2 = 0
          exact hkill ⟨kb, hkb⟩
        have h2 : χ (alg.Γ vS (alg.β vS ka)) = 0 := by
          change l1 * (D_lin (alg.Γ vS (alg.β vS ka))).1 +
            l2 * (D_lin (alg.Γ vS (alg.β vS ka))).2 = 0
          exact hkill ⟨ka, hka⟩
        rw [h1, h2, smul_zero, smul_zero, sub_self, smul_zero]
    by_cases hk3 : k3 = 0
    · have hk12 : k1 ≠ 0 ∨ k2 ≠ 0 := hk_ne.imp_right fun h => h.resolve_right (not_not.mpr hk3)
      refine of_split1 (mk_line_split 0 1 1 0 k1 k2 (by simp) hk12 fun u => ?_)
      simp only [one_smul, zero_smul, add_zero, hD_M1]
      have h := (hk_rel u).1; rw [hk3, zero_mul, add_zero] at h; exact h
    · by_cases hk1 : k1 = 0
      · refine of_split1 (mk_line_split 1 0 0 1 k2 k3 (by simp) (Or.inr hk3) fun u => ?_)
        simp only [one_smul, zero_smul, zero_add, hD_M2, (hβ2_eq u).2]
        have h := (hk_rel u).2; rw [hk1, zero_mul, zero_add] at h; exact h
      · let c₁ := k1 * k3⁻¹; let c₂ := k2 * k3⁻¹
        have ha3_eq : ∀ u : K, a3 u = -(c₁ * a1 u + c₂ * a2 u) := fun u => by
          have h := (hk_rel u).1
          apply mul_right_cancel₀ hk3
          calc a3 u * k3 = k3 * a3 u := by ring
            _ = -(k1 * a1 u + k2 * a2 u) := by linear_combination h
            _ = -(c₁ * a1 u + c₂ * a2 u) * k3 := by
                  dsimp only [c₁, c₂]
                  calc -(k1 * a1 u + k2 * a2 u)
                      = -(k1 * (k3⁻¹ * k3) * a1 u + k2 * (k3⁻¹ * k3) * a2 u) := by
                          rw [inv_mul_cancel₀ hk3]; ring
                    _ = -((k1 * k3⁻¹) * a1 u + (k2 * k3⁻¹) * a2 u) * k3 := by ring
        have ha4_eq : ∀ u : K, a4 u = -(c₁ * a2 u + c₂ * a3 u) := fun u => by
          have h := (hk_rel u).2
          apply mul_right_cancel₀ hk3
          calc a4 u * k3 = k3 * a4 u := by ring
            _ = -(k1 * a2 u + k2 * a3 u) := by linear_combination h
            _ = -(c₁ * a2 u + c₂ * a3 u) * k3 := by
                  dsimp only [c₁, c₂]
                  calc -(k1 * a2 u + k2 * a3 u)
                      = -(k1 * (k3⁻¹ * k3) * a2 u + k2 * (k3⁻¹ * k3) * a3 u) := by
                          rw [inv_mul_cancel₀ hk3]; ring
                    _ = -((k1 * k3⁻¹) * a2 u + (k2 * k3⁻¹) * a3 u) * k3 := by ring
        by_cases hroot : ∃ r1 : ZMod p, r1 ^ 2 + c₂ * r1 + c₁ = 0
        · obtain ⟨r1, hr1⟩ := hroot
          let r2 := -(c₂ + r1)
          have hsum_r : r1 + r2 = -c₂ := by dsimp only [r2]; ring
          have hprod_r : r1 * r2 = c₁ := by dsimp only [r2]; linear_combination -hr1
          refine of_split1 (mk_line_split 1 0 (-r2) 1 (-r1) 1 (by simp) (Or.inr one_ne_zero)
            fun u => ?_)
          have hμ1_1 : μ1 (alg.β e₁ u.1) = a1 u := rfl
          have hμ2_1 : μ2 (alg.β e₁ u.1) = a2 u := rfl
          have hμ3_1 : μ3 (alg.β e₁ u.1) = a3 u := rfl
          have hμ3_2 : μ3 (alg.β e₂ u.1) = a4 u := rfl
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, one_smul,
            hD_M1, hD_M2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            (hβ2_eq u).1, (hβ2_eq u).2, hμ1_1, hμ2_1, hμ3_1, hμ3_2, ha3_eq u, ha4_eq u]
          rw [← hprod_r, show c₂ = -(r1 + r2) by linear_combination -hsum_r]
          ring
        · push Not at hroot
          let A : K →ₗ[ZMod p] (ZMod p × ZMod p) := a1.prod a2
          by_cases hA_surj : Function.Surjective A
          · refine absorbAlg_density_h2_irred alg e₁ e₂ hE2_compl hind_e c₁ c₂ hroot D_lin A
              hA_surj (fun x1 y1 x2 y2 u => ?_) α ι b c
            have hμ1_1 : μ1 (alg.β e₁ u.1) = a1 u := rfl
            have hμ2_1 : μ2 (alg.β e₁ u.1) = a2 u := rfl
            have hμ3_1 : μ3 (alg.β e₁ u.1) = a3 u := rfl
            have hμ3_2 : μ3 (alg.β e₂ u.1) = a4 u := rfl
            have hA1 : (A u).1 = a1 u := rfl
            have hA2 : (A u).2 = a2 u := rfl
            ext
            · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                hD_M1, hD_M2, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                (hβ2_eq u).1, (hβ2_eq u).2, hμ1_1, hμ2_1, hμ3_1, hμ3_2, ha3_eq u, ha4_eq u,
                k2Act, k2Mul, hA1, hA2]
              ring
            · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                hD_M1, hD_M2, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
                (hβ2_eq u).1, (hβ2_eq u).2, hμ1_1, hμ2_1, hμ3_1, hμ3_2, ha3_eq u, ha4_eq u,
                k2Act, k2Mul, hA1, hA2]
              ring
          · have hrg_le : Module.finrank (ZMod p) (LinearMap.range A) ≤ 1 := by
              by_contra hgt
              have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
                rw [Module.finrank_prod, Module.finrank_self]
              have htop : LinearMap.range A = ⊤ := Submodule.eq_top_of_finrank_eq
                (le_antisymm (Submodule.finrank_le _) (by rw [h2]; omega))
              exact hA_surj (LinearMap.range_eq_top.mp htop)
            have hex_l : ∃ l1 l2 : ZMod p, (l1 ≠ 0 ∨ l2 ≠ 0) ∧
                ∀ u : K, l1 * a1 u + l2 * a2 u = 0 := by
              let ev : (Fin 2 → ZMod p) →ₗ[ZMod p] (LinearMap.range A →ₗ[ZMod p] ZMod p) :=
                { toFun := fun l =>
                    (l 0 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) +
                      l 1 • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp
                        (LinearMap.range A).subtype
                  map_add' := fun _ _ => LinearMap.ext fun _ => by simp; ring
                  map_smul' := fun _ _ => LinearMap.ext fun _ => by simp; ring }
              have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker ev) := by
                have h1 := finrank_range_add_ker_n8 ev
                have h2 : Module.finrank (ZMod p) (LinearMap.range ev) ≤ 1 :=
                  (Submodule.finrank_le _).trans (by
                    rw [finrank_linearMap_eq_n8, Module.finrank_self, mul_one]; exact hrg_le)
                have h3 : Module.finrank (ZMod p) (Fin 2 → ZMod p) = 2 := by simp
                omega
              have hex : ∃ l : Fin 2 → ZMod p, l ≠ 0 ∧ ev l = 0 := by
                by_contra hall; push Not at hall
                have hb : LinearMap.ker ev = ⊥ := eq_bot_iff.mpr fun l hl => by
                  by_contra hne; exact hall l hne (LinearMap.mem_ker.mp hl)
                rw [hb, finrank_bot] at hker_pos; omega
              obtain ⟨l, hl_ne, hl0⟩ := hex
              have hne : l 0 ≠ 0 ∨ l 1 ≠ 0 := by
                by_contra h0; push Not at h0; exact hl_ne (funext fun i => by fin_cases i <;> tauto)
              refine ⟨l 0, l 1, hne, fun u => ?_⟩
              have := LinearMap.congr_fun hl0 ⟨A u, ⟨u, rfl⟩⟩
              simpa [ev, A] using this
            obtain ⟨l1, l2, hl_ne, hl_rel⟩ := hex_l
            refine of_split1 (mk_line_split 0 1 1 0 l1 l2 (by simp) hl_ne fun u => ?_)
            simp only [one_smul, zero_smul, add_zero, hD_M1]; exact hl_rel u

/-- Case `h = 2` (`dim W = 3`, `∀ χ ≠ 0, d(χ) = 2`, all `p ≥ 2`, arbitrary `K`):
closes Eq. (R13.1) of the appendix with `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_conjRank_two {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh2 : alg.conjRank = 2)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  let K := alg.actionKer
  obtain ⟨V₀, hV₀_compl'⟩ := Submodule.exists_isCompl K
  have hV₀_compl : IsCompl V₀ K := hV₀_compl'.symm
  have hV₀_dim : Module.finrank (ZMod p) V₀ = 2 := by
    have h1 := finrank_range_add_ker_n8 alg.Γ
    have h2 : Module.finrank (ZMod p) V₀ + Module.finrank (ZMod p) alg.Γ.ker =
        Module.finrank (ZMod p) V := by
      have h := finrank_sup_eq_add_of_disjoint_n8 V₀ K hV₀_compl.disjoint
      rw [hV₀_compl.codisjoint.eq_top, finrank_top] at h
      exact h.symm
    change Module.finrank (ZMod p) V₀ = 2
    change alg.conjRank + Module.finrank (ZMod p) alg.Γ.ker = Module.finrank (ZMod p) V at h1
    rw [hh2] at h1; omega
  let b0 := (Module.finBasis (ZMod p) V₀).reindex (finCongr hV₀_dim)
  let e1_0 : V := (b0 0).1; let e2_0 : V := (b0 1).1
  have hV₀_span : ∀ v : V, v ∈ V₀ ↔ ∃ x y : ZMod p, x • e1_0 + y • e2_0 = v := by
    intro v; constructor
    · intro hv
      have h := congrArg Subtype.val (b0.sum_repr ⟨v, hv⟩); rw [Fin.sum_univ_two] at h
      exact ⟨b0.repr ⟨v, hv⟩ 0, b0.repr ⟨v, hv⟩ 1, h⟩
    · rintro ⟨x, y, rfl⟩; exact V₀.add_mem (V₀.smul_mem _ (b0 0).2) (V₀.smul_mem _ (b0 1).2)
  have hlin0 : ∀ x y : ZMod p, x • e1_0 + y • e2_0 ∈ K → x = 0 ∧ y = 0 := by
    intro x y hm
    have hmem : x • e1_0 + y • e2_0 ∈ V₀ ⊓ K := ⟨(hV₀_span _).mpr ⟨x, y, rfl⟩, hm⟩
    rw [hV₀_compl.disjoint.eq_bot] at hmem
    have h0 : x • b0 0 + y • b0 1 = 0 := Subtype.ext ((Submodule.mem_bot _).mp hmem)
    have hrep := congrArg b0.repr h0
    exact ⟨by simpa [map_add, map_smul, b0.repr_self] using congrFun (congrArg DFunLike.coe hrep) 0,
      by simpa [map_add, map_smul, b0.repr_self] using congrFun (congrArg DFunLike.coe hrep) 1⟩
  have hΓ_surj : ∀ v ∈ V₀, v ≠ 0 → Function.Surjective (alg.Γ v) := by
    intro v hv hv0
    have hvK : v ∉ K := fun h => by
      have hm : v ∈ V₀ ⊓ K := ⟨hv, h⟩
      rw [hV₀_compl.disjoint.eq_bot] at hm
      exact hv0 ((Submodule.mem_bot _).mp hm)
    by_contra hns
    have hrg_lt : Module.finrank (ZMod p) (LinearMap.range (alg.Γ v)) < 2 := by
      have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      by_contra hge
      have htop : LinearMap.range (alg.Γ v) = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by rw [h2]; omega))
      exact hns (LinearMap.range_eq_top.mp htop)
    have hex_χ : ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ ∀ w : W, χ (alg.Γ v w) = 0 := by
      let ev : ((ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) →ₗ[ZMod p]
          (LinearMap.range (alg.Γ v) →ₗ[ZMod p] ZMod p) :=
        { toFun := fun χ => χ.comp (LinearMap.range (alg.Γ v)).subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
      have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker ev) := by
        have h1 := finrank_range_add_ker_n8 ev
        have h2 : Module.finrank (ZMod p) (LinearMap.range ev) ≤
            Module.finrank (ZMod p) (LinearMap.range (alg.Γ v)) :=
          (Submodule.finrank_le _).trans (by rw [finrank_linearMap_eq_n8, Module.finrank_self,
            mul_one])
        have h3 : Module.finrank (ZMod p) ((ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) = 2 := by
          rw [finrank_linearMap_eq_n8, Module.finrank_prod, Module.finrank_self]
        omega
      have hex : ∃ χ, χ ≠ 0 ∧ ev χ = 0 := by
        by_contra hall; push Not at hall
        have hb : LinearMap.ker ev = ⊥ := eq_bot_iff.mpr fun χ hχ => by
          by_contra hne; exact hall χ hne (LinearMap.mem_ker.mp hχ)
        rw [hb, finrank_bot] at hker_pos; omega
      obtain ⟨χ, hχ, hev0⟩ := hex
      exact ⟨χ, hχ, fun w => LinearMap.congr_fun hev0 ⟨alg.Γ v w, ⟨w, rfl⟩⟩⟩
    obtain ⟨χ, hχ, hχv⟩ := hex_χ
    have hle1 : alg.funcRank χ ≤ 1 := by
      let Φ := (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
      have h1 := finrank_range_add_ker_n8 Φ
      have h2 := finrank_range_add_ker_n8 alg.Γ
      have hK_lt : Module.finrank (ZMod p) K < Module.finrank (ZMod p) (alg.funcKer χ) := by
        have hleK : K ≤ alg.funcKer χ := fun k hk => (alg.mem_funcKer_iff χ k).mpr fun w => by
          rw [LinearMap.mem_ker.mp hk, LinearMap.zero_apply, map_zero]
        by_contra hge
        have heq : K = alg.funcKer χ := Submodule.eq_of_le_of_finrank_eq hleK
          (le_antisymm (Submodule.finrank_mono hleK) (by omega))
        exact hvK (heq ▸ (alg.mem_funcKer_iff χ v).mpr hχv)
      change alg.funcRank χ + Module.finrank (ZMod p) (alg.funcKer χ) =
        Module.finrank (ZMod p) V at h1
      change alg.conjRank + Module.finrank (ZMod p) K = Module.finrank (ZMod p) V at h2
      rw [hh2] at h2; omega
    have := hd2 χ hχ; omega
  have he1_ne : e1_0 ≠ 0 := fun h => one_ne_zero (hlin0 1 0 (by simp [h])).1
  have he2_ne : e2_0 ≠ 0 := fun h => one_ne_zero (hlin0 0 1 (by simp [h])).2
  have hM1_surj : Function.Surjective (alg.Γ e1_0) := hΓ_surj e1_0 (b0 0).2 he1_ne
  have hM2_surj : Function.Surjective (alg.Γ e2_0) := hΓ_surj e2_0 (b0 1).2 he2_ne
  have hex_ker : ∀ (M : W →ₗ[ZMod p] (ZMod p × ZMod p)), Function.Surjective M →
      ∃ w : W, w ≠ 0 ∧ M w = 0 := fun M hM => by
    have h1 := finrank_range_add_ker_n8 M
    rw [LinearMap.range_eq_top.mpr hM, finrank_top, Module.finrank_prod, Module.finrank_self,
      hW] at h1
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.ker M) := by omega
    by_contra hall; push Not at hall
    have hb : LinearMap.ker M = ⊥ := eq_bot_iff.mpr fun w hw => by
      by_contra hne; exact hall w hne (LinearMap.mem_ker.mp hw)
    rw [hb, finrank_bot] at hpos; omega
  obtain ⟨w3_0, hw3_ne, hw3_ker⟩ := hex_ker (alg.Γ e1_0) hM1_surj
  obtain ⟨w1, hw1_ne, hw1_ker⟩ := hex_ker (alg.Γ e2_0) hM2_surj
  let d1 : ZMod p × ZMod p := alg.Γ e1_0 w1
  let d2 : ZMod p × ZMod p := alg.Γ e2_0 w3_0
  have hw_faith : ∀ w : W, alg.Γ e1_0 w = 0 → alg.Γ e2_0 w = 0 → w = 0 := fun w h1 h2 => by
    have hm : w ∈ ⨅ v : V, LinearMap.ker (alg.Γ v) := by
      rw [Submodule.mem_iInf]; intro v; rw [LinearMap.mem_ker]
      have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
      obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨x, y, rfl⟩ := (hV₀_span v0).mp hv0
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h1, h2,
        LinearMap.mem_ker.mp hk, smul_zero, add_zero]
    rw [alg.Γ_faith] at hm; exact (Submodule.mem_bot _).mp hm
  have hd_ind : ∀ r1 r2 : ZMod p, r1 • d1 + r2 • d2 = 0 → r1 = 0 ∧ r2 = 0 := by
    by_contra hdep; push Not at hdep
    obtain ⟨r1, r2, heq, hne⟩ := hdep
    have hd1_ne : d1 ≠ 0 := fun h0 => hw1_ne (hw_faith w1 h0 hw1_ker)
    let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun d => (-d1.2) * d.1 + d1.1 * d.2
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring }
    have hχ_ne : χ ≠ 0 := fun h0 => by
      have h1 : d1.2 = 0 := neg_eq_zero.mp (by simpa [χ] using LinearMap.congr_fun h0 (1, 0))
      have h2 : d1.1 = 0 := by simpa [χ] using LinearMap.congr_fun h0 (0, 1)
      exact hd1_ne (Prod.ext h2 h1)
    have hχd1 : χ d1 = 0 := by change (-d1.2) * d1.1 + d1.1 * d1.2 = 0; ring
    have hχd2 : χ d2 = 0 := by
      have hr2 : r2 ≠ 0 := fun hr2 => by
        rw [hr2, zero_smul, add_zero] at heq
        exact hne ((smul_eq_zero.mp heq).resolve_right hd1_ne) hr2
      have h0 := congrArg χ heq
      rw [map_add, map_smul, map_smul, hχd1, smul_zero, zero_add, map_zero, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hr2
    have hW13_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({w1, w3_0} : Set W)) = 2 := by
      have hind13 : ∀ a b : ZMod p, a • w1 + b • w3_0 = 0 → a = 0 ∧ b = 0 := fun a b h => by
        have h1 := congrArg (alg.Γ e1_0) h
        rw [map_add, map_smul, map_smul, hw3_ker, smul_zero, add_zero, map_zero] at h1
        have ha : a = 0 := (smul_eq_zero.mp h1).resolve_right hd1_ne
        rw [ha, zero_smul, zero_add] at h
        exact ⟨ha, (smul_eq_zero.mp h).resolve_right hw3_ne⟩
      let g : (Fin 2 → ZMod p) →ₗ[ZMod p] Submodule.span (ZMod p) ({w1, w3_0} : Set W) :=
        { toFun := fun q => ⟨q 0 • w1 + q 1 • w3_0, Submodule.mem_span_pair.mpr ⟨q 0, q 1, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (by
            change (a 0 + b 0) • w1 + (a 1 + b 1) • w3_0 =
              (a 0 • w1 + a 1 • w3_0) + (b 0 • w1 + b 1 • w3_0)
            simp only [add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by
            change (r * a 0) • w1 + (r * a 1) • w3_0 = r • (a 0 • w1 + a 1 • w3_0)
            simp only [mul_smul, smul_add]) }
      have hg_bij : Function.Bijective g := by
        constructor
        · rw [injective_iff_map_eq_zero]; intro q hq
          obtain ⟨h0, h1⟩ := hind13 (q 0) (q 1) (congrArg Subtype.val hq)
          funext i; fin_cases i <;> assumption
        · rintro ⟨w, hw⟩; rw [Submodule.mem_span_pair] at hw; obtain ⟨a, b, rfl⟩ := hw
          exact ⟨![a, b], Subtype.ext rfl⟩
      rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg_bij)]; simp
    let S13 := Submodule.span (ZMod p) ({w1, w3_0} : Set W)
    let Φ := (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
    have hkill : ∀ v : V, S13 ≤ LinearMap.ker (Φ v) := fun v => by
      rw [Submodule.span_le]
      have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
      obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨x, y, rfl⟩ := (hV₀_span v0).mp hv0
      rintro w (hw | hw)
      · rw [hw]; change χ (alg.Γ (x • e1_0 + y • e2_0 + k) w1) = 0
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          hw1_ker, LinearMap.mem_ker.mp hk, smul_zero, add_zero]
        change x * χ d1 = 0; rw [hχd1, mul_zero]
      · rw [hw]; change χ (alg.Γ (x • e1_0 + y • e2_0 + k) w3_0) = 0
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          hw3_ker, LinearMap.mem_ker.mp hk, smul_zero, add_zero, zero_add]
        change y * χ d2 = 0; rw [hχd2, mul_zero]
    let liftQ : LinearMap.range Φ →ₗ[ZMod p] ((W ⧸ S13) →ₗ[ZMod p] ZMod p) :=
      { toFun := fun ℓ => Submodule.liftQ S13 ℓ.1
          (by obtain ⟨v, hv⟩ := ℓ.2; rw [← hv]; exact hkill v)
        map_add' := fun _ _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
        map_smul' := fun _ _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl) }
    have hlift_inj : Function.Injective liftQ := by
      rw [injective_iff_map_eq_zero]; intro ℓ hℓ
      apply Subtype.ext; apply LinearMap.ext; intro w
      exact LinearMap.congr_fun hℓ (Submodule.Quotient.mk w)
    have hq_dim : Module.finrank (ZMod p) (W ⧸ S13) = 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank S13
      have hS13 : Module.finrank (ZMod p) S13 = 2 := hW13_dim
      rw [hW, hS13] at h1; omega
    have hle1 : alg.funcRank χ ≤ 1 := by
      calc alg.funcRank χ
          ≤ Module.finrank (ZMod p) ((W ⧸ S13) →ₗ[ZMod p] ZMod p) :=
              LinearMap.finrank_le_finrank_of_injective hlift_inj
        _ = 1 := by rw [finrank_linearMap_eq_n8, hq_dim, Module.finrank_self, mul_one]
    have := hd2 χ hχ_ne; omega
  have hdet_d : d1.1 * d2.2 - d1.2 * d2.1 ≠ 0 := fun h0 => by
    by_cases h1 : d1.1 ≠ 0
    · have := hd_ind (-d2.1) d1.1 (Prod.ext (by simp; ring) (by simp; linear_combination h0))
      exact h1 this.2
    · push Not at h1
      have h2 : d1.2 ≠ 0 := fun h2 => one_ne_zero (hd_ind 1 0 (by
        have : d1 = 0 := Prod.ext h1 h2; simp [this])).1
      have := hd_ind (-d2.2) d1.2 (Prod.ext (by simp; linear_combination -h0) (by simp; ring))
      exact h2 this.2
  let Δd := d1.1 * d2.2 - d1.2 * d2.1
  let D_lin : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun d => ((d2.2 * d.1 - d2.1 * d.2) * Δd⁻¹, (-d1.2 * d.1 + d1.1 * d.2) * Δd⁻¹)
      invFun := fun v => v.1 • d1 + v.2 • d2
      left_inv := fun d => by
        ext
        · calc ((d2.2 * d.1 - d2.1 * d.2) * Δd⁻¹) * d1.1 +
                ((-d1.2 * d.1 + d1.1 * d.2) * Δd⁻¹) * d2.1
              = d.1 * (Δd * Δd⁻¹) := by dsimp only [Δd]; ring
            _ = d.1 := by rw [mul_inv_cancel₀ hdet_d, mul_one]
        · calc ((d2.2 * d.1 - d2.1 * d.2) * Δd⁻¹) * d1.2 +
                ((-d1.2 * d.1 + d1.1 * d.2) * Δd⁻¹) * d2.2
              = d.2 * (Δd * Δd⁻¹) := by dsimp only [Δd]; ring
            _ = d.2 := by rw [mul_inv_cancel₀ hdet_d, mul_one]
      right_inv := fun v => by
        ext
        · calc (d2.2 * (v.1 * d1.1 + v.2 * d2.1) - d2.1 * (v.1 * d1.2 + v.2 * d2.2)) * Δd⁻¹
              = v.1 * (Δd * Δd⁻¹) := by dsimp only [Δd]; ring
            _ = v.1 := by rw [mul_inv_cancel₀ hdet_d, mul_one]
        · calc (-d1.2 * (v.1 * d1.1 + v.2 * d2.1) + d1.1 * (v.1 * d1.2 + v.2 * d2.2)) * Δd⁻¹
              = v.2 * (Δd * Δd⁻¹) := by dsimp only [Δd]; ring
            _ = v.2 := by rw [mul_inv_cancel₀ hdet_d, mul_one]
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp <;> ring }
  have hD_d1 : D_lin d1 = (1, 0) := by
    have h : D_lin.symm (1, 0) = d1 := by simp [D_lin]
    rw [← h, D_lin.apply_symm_apply]
  have hD_d2 : D_lin d2 = (0, 1) := by
    have h : D_lin.symm (0, 1) = d2 := by simp [D_lin]
    rw [← h, D_lin.apply_symm_apply]
  obtain ⟨w2_0, hw2_0⟩ := hM1_surj d2
  let c0 := (D_lin (alg.Γ e2_0 w2_0)).1
  let c_adj := (D_lin (alg.Γ e2_0 w2_0)).2
  let w2 : W := w2_0 - c_adj • w3_0
  have hw2_M1 : alg.Γ e1_0 w2 = d2 := by
    dsimp only [w2]; rw [map_sub, map_smul, hw3_ker, smul_zero, sub_zero, hw2_0]
  have hw2_M2 : alg.Γ e2_0 w2 = c0 • d1 := by
    apply D_lin.injective
    dsimp only [w2]
    simp only [map_sub, map_smul, hD_d1, show alg.Γ e2_0 w3_0 = d2 from rfl, hD_d2]
    ext <;> simp [c0, c_adj]
  have hc0_ne : c0 ≠ 0 := fun hc0 => by
    have hw2_ker2 : alg.Γ e2_0 w2 = 0 := by rw [hw2_M2, hc0, zero_smul]
    have hind12 : ∀ a b : ZMod p, a • w1 + b • w2 = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have h1 := congrArg (alg.Γ e1_0) h
      rw [map_add, map_smul, map_smul, hw2_M1, map_zero] at h1
      exact hd_ind a b h1
    have hker2_ge : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker (alg.Γ e2_0)) := by
      let g : (Fin 2 → ZMod p) →ₗ[ZMod p] LinearMap.ker (alg.Γ e2_0) :=
        { toFun := fun q => ⟨q 0 • w1 + q 1 • w2, by
            rw [LinearMap.mem_ker, map_add, map_smul, map_smul, hw1_ker, hw2_ker2, smul_zero,
              smul_zero, add_zero]⟩
          map_add' := fun a b => Subtype.ext (by
            change (a 0 + b 0) • w1 + (a 1 + b 1) • w2 =
              (a 0 • w1 + a 1 • w2) + (b 0 • w1 + b 1 • w2)
            simp only [add_smul]; abel)
          map_smul' := fun r a => Subtype.ext (by
            change (r * a 0) • w1 + (r * a 1) • w2 = r • (a 0 • w1 + a 1 • w2)
            simp only [mul_smul, smul_add]) }
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]; intro q hq
        obtain ⟨h0, h1⟩ := hind12 (q 0) (q 1) (congrArg Subtype.val hq)
        funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hg_inj
    have h1 := finrank_range_add_ker_n8 (alg.Γ e2_0)
    rw [LinearMap.range_eq_top.mpr hM2_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, hW] at h1
    omega
  let e₁ : V := e1_0
  let e₂ : V := c0⁻¹ • e2_0
  let w3 : W := c0 • w3_0
  have hM1_w1 : D_lin (alg.Γ e₁ w1) = (1, 0) := hD_d1
  have hM1_w2 : D_lin (alg.Γ e₁ w2) = (0, 1) := by rw [hw2_M1, hD_d2]
  have hM1_w3 : D_lin (alg.Γ e₁ w3) = (0, 0) := by
    dsimp only [e₁, w3]; rw [map_smul, hw3_ker, smul_zero, map_zero]; rfl
  have hM2_w1 : D_lin (alg.Γ e₂ w1) = (0, 0) := by
    dsimp only [e₂]; rw [map_smul, LinearMap.smul_apply, hw1_ker, smul_zero, map_zero]; rfl
  have hM2_w2 : D_lin (alg.Γ e₂ w2) = (1, 0) := by
    dsimp only [e₂]; rw [map_smul, LinearMap.smul_apply, hw2_M2, smul_smul,
      inv_mul_cancel₀ hc0_ne, one_smul, hD_d1]
  have hM2_w3 : D_lin (alg.Γ e₂ w3) = (0, 1) := by
    dsimp only [e₂, w3]
    rw [map_smul (alg.Γ (c0⁻¹ • e2_0)), map_smul alg.Γ, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ hc0_ne, one_smul]
    exact hD_d2
  have hind_e : ∀ x y : ZMod p, x • e₁ + y • e₂ ∈ K → x = 0 ∧ y = 0 := fun x y hm => by
    have h1 : x • e1_0 + (y * c0⁻¹) • e2_0 ∈ K := by
      simpa [e₁, e₂, smul_smul] using hm
    obtain ⟨hx, hy⟩ := hlin0 _ _ h1
    exact ⟨hx, (mul_eq_zero.mp hy).resolve_right (inv_ne_zero hc0_ne)⟩
  have hV_eq : Submodule.span (ZMod p) ({e₁, e₂} : Set V) = V₀ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro v (rfl | rfl)
      · exact (b0 0).2
      · exact V₀.smul_mem _ (b0 1).2
    · intro v hv; obtain ⟨x, y, rfl⟩ := (hV₀_span v).mp hv
      refine Submodule.mem_span_pair.mpr ⟨x, y * c0, ?_⟩
      dsimp only [e₁, e₂]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc0_ne, mul_one]
  have hE2_compl : IsCompl (Submodule.span (ZMod p) ({e₁, e₂} : Set V)) K := hV_eq ▸ hV₀_compl
  have hw_ind : ∀ r1 r2 r3 : ZMod p, r1 • w1 + r2 • w2 + r3 • w3 = 0 →
      r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := fun r1 r2 r3 h => by
    have h1 := congrArg (D_lin.toLinearMap.comp (alg.Γ e₁)) h
    have h2 := congrArg (D_lin.toLinearMap.comp (alg.Γ e₂)) h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul, map_zero,
      hM1_w1, hM1_w2, hM1_w3, hM2_w1, hM2_w2, hM2_w3] at h1 h2
    exact ⟨by simpa using congrArg Prod.fst h1, by simpa using congrArg Prod.snd h1,
      by simpa using congrArg Prod.snd h2⟩
  let toW : (Fin 3 → ZMod p) →ₗ[ZMod p] W :=
    { toFun := fun q => q 0 • w1 + q 1 • w2 + q 2 • w3
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  have htoW_inj : Function.Injective toW := by
    rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨h0, h1, h2⟩ := hw_ind (q 0) (q 1) (q 2) hq
    funext i; fin_cases i <;> assumption
  have htoW_bij : Function.Bijective toW :=
    ⟨htoW_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hW]; simp) |>.mp htoW_inj⟩
  let eW : (Fin 3 → ZMod p) ≃ₗ[ZMod p] W := LinearEquiv.ofBijective toW htoW_bij
  let μ1 : W →ₗ[ZMod p] ZMod p := (LinearMap.proj 0).comp eW.symm.toLinearMap
  let μ2 : W →ₗ[ZMod p] ZMod p := (LinearMap.proj 1).comp eW.symm.toLinearMap
  let μ3 : W →ₗ[ZMod p] ZMod p := (LinearMap.proj 2).comp eW.symm.toLinearMap
  have hw_dec : ∀ w : W, w = μ1 w • w1 + μ2 w • w2 + μ3 w • w3 := fun w =>
    (eW.apply_symm_apply w).symm
  have hD_M1 : ∀ w : W, D_lin (alg.Γ e₁ w) = (μ1 w, μ2 w) := fun w => by
    conv_lhs => rw [hw_dec w]
    simp only [map_add, map_smul, hM1_w1, hM1_w2, hM1_w3]; ext <;> simp
  have hD_M2 : ∀ w : W, D_lin (alg.Γ e₂ w) = (μ2 w, μ3 w) := fun w => by
    conv_lhs => rw [hw_dec w]
    simp only [map_add, map_smul, hM2_w1, hM2_w2, hM2_w3]; ext <;> simp
  exact absorbAlg_density_of_conjRank_two_norm alg hW e₁ e₂ hE2_compl hind_e D_lin
    d1 d2 hD_d1 hD_d2 μ1 μ2 μ3 hD_M1 hD_M2 α ι b c

end N8H2

/-! ### 4. Combined Theorem N8 -/

section TheoremN8

/-- **Theorem N8 (all `p ≥ 2`, all `m ≥ 0`, arbitrary `K`):**
For `dim W = 3`, Eq. (R13.1) of the appendix satisfies `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}` whenever
`h ∈ {1, 2, 5, 6}` or there exists a nonzero `χ ∈ (𝔽_p²)*` with `d(χ) ≤ 1`. -/
theorem absorbAlg_density_of_N8 {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hcase : alg.conjRank = 1 ∨ alg.conjRank = 2 ∨ alg.conjRank = 5 ∨ alg.conjRank = 6 ∨
      ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ alg.funcRank χ ≤ 1)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  by_cases hd1 : ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ alg.funcRank χ ≤ 1
  · obtain ⟨χ, hχ, hd⟩ := hd1
    exact absorbAlg_density_of_partial_split alg (partialSplit_of_funcRank_le_one alg χ hχ hd)
      α ι b c
  · rcases hcase with hh1 | hh2 | hh5 | hh6 | hχ
    · exact absorbAlg_density_of_partial_split alg (partialSplit_of_conjRank_one alg hh1)
        α ι b c
    · have hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ := by
        intro χ hχ
        by_contra hlt; exact hd1 ⟨χ, hχ, by omega⟩
      exact absorbAlg_density_of_conjRank_two alg hW hh2 hd2 α ι b c
    · exact absorbAlg_density_of_partial_split alg (partialSplit_of_conjRank_five alg hW hh5)
        α ι b c
    · exact (absorbAlg_density_of_partial_split alg (partialSplit_of_conjRank_six alg hW hh6)
        α ι b c).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide)))
    · exact absurd hχ hd1

end TheoremN8

end AmitClass3Rank2
