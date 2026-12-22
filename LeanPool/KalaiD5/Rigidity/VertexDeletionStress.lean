/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Induced
public import LeanPool.KalaiD5.Rigidity.PolygonIsostatic

/-!
# Stresses on all bars, and equilibrium at a vertex

Auxiliary results for the vertex-deletion lemma (proof steps (0), (3) and (4)), used in
`KalaiD5.Rigidity.VertexDeletion`.

To compare stresses on two frameworks, a stress `ω : B →₀ ℝ` is extended by zero to a function
`Sym2 E →₀ ℝ` supported on `B`, with the same combination of rows
(`equilibriumMap_apply_eq_linearCombination`); `stressSpace_ne_bot_iff` states `S(B) ≠ 0` in this
form. The remaining results:
* `eq_zero_of_support_subset_face`: a stress of `B_X` all of whose bars lie in a 2-face `F` is
  zero.
* `linearCombination_barRow_apply_of_notMem`, `linearCombination_barRow_mem_eqLoads`: values of a
  combination of rows.
* `eq_zero_of_support_subset_pair`: equilibrium at a vertex with two linearly independent stressed
  directions forces their coefficients to vanish.
* `eq_zero_of_ncard_extremePoints_eq_three`: the case of a triangle `C ∋ x` (case A of the proof).
* `isEdge_of_ncard_extremePoints_eq_three`: a triangle has no diagonal.

Everything here is general: no reference to dimension five.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Stresses extended by zero to all bars -/

/-- The equilibrium map of `B` applied to `ω` is the combination of rows of the extension of `ω`
by zero to all of `Sym2 E`. -/
theorem equilibriumMap_apply_eq_linearCombination (B : Set (Sym2 E)) (ω : B →₀ ℝ) :
    equilibriumMap B ω =
      Finsupp.linearCombination ℝ barRow (Finsupp.mapDomain Subtype.val ω) := by
  rw [Finsupp.linearCombination_mapDomain]
  rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- The extension of `ω : B →₀ ℝ` by zero to all bars is supported on `B`. -/
theorem support_mapDomain_subtypeVal_subset {B : Set (Sym2 E)} (ω : B →₀ ℝ) :
    ↑(Finsupp.mapDomain Subtype.val ω).support ⊆ B := by
  classical
  intro e he
  obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
  exact e'.2

omit [AddCommGroup E] [Module ℝ E] in
/-- The extension of a nonzero `ω : B →₀ ℝ` by zero to all bars is nonzero. -/
theorem mapDomain_subtypeVal_ne_zero {B : Set (Sym2 E)} {ω : B →₀ ℝ} (hω : ω ≠ 0) :
    Finsupp.mapDomain Subtype.val ω ≠ 0 := fun h ↦
  hω (Finsupp.mapDomain_injective Subtype.val_injective (h.trans Finsupp.mapDomain_zero.symm))

/-- `S(B) ≠ 0` iff some nonzero `f : Sym2 E →₀ ℝ` supported on `B` satisfies `∑ f_e ρ_e = 0`
(with stresses extended by zero to all bars). -/
theorem stressSpace_ne_bot_iff {B : Set (Sym2 E)} :
    stressSpace B ≠ ⊥ ↔ ∃ f : Sym2 E →₀ ℝ, f ≠ 0 ∧ ↑f.support ⊆ B ∧
      Finsupp.linearCombination ℝ barRow f = 0 := by
  constructor
  · intro h
    obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨_, mapDomain_subtypeVal_ne_zero hω0, support_mapDomain_subtypeVal_subset ω, ?_⟩
    rw [← equilibriumMap_apply_eq_linearCombination]
    exact hω
  · rintro ⟨f, hf0, hfB, hf⟩ hbot
    have hrange : ↑f.support ⊆ Set.range (Subtype.val : B → Sym2 E) := by
      rwa [Subtype.range_coe]
    have hω := Finsupp.mapDomain_comapDomain _ Subtype.val_injective f hrange
    have hmem : Finsupp.comapDomain Subtype.val f Subtype.val_injective.injOn ∈ stressSpace B := by
      change equilibriumMap B _ = 0
      rw [equilibriumMap_apply_eq_linearCombination, hω, hf]
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem, Finsupp.mapDomain_zero] at hω
    exact hf0 hω.symm

/-- A face of rank `3` (a 2-face) has a two-dimensional vector span. -/
theorem Face.finrank_vectorSpan_eq_two_of_rank_eq_three {P : Set E} {C : Face P}
    (h : C.rank = 3) : finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 := by
  have hne : (C : Set E).Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [(Face.rank_eq_zero_iff C).2 h0] at h
    omega
  have := C.rank_eq_finrank_vectorSpan_add_one hne
  omega

/-- A function on bars supported on `B_X`, all of whose bars lie in a 2-face `F` of `X`, with
`∑ f_e ρ_e = 0`, vanishes: it is a stress of `B_F = B_X ∩ binom(F, 2)`,
and `S(B_F) = 0`. -/
theorem eq_zero_of_support_subset_face {X : Set E} (hX : PolytopeSet X) (a : ApexChoice X)
    (F : Face X) (h2 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 2) {f : Sym2 E →₀ ℝ}
    (hB : ↑f.support ⊆ twoSkeleton X a) (hF : ∀ e ∈ f.support, ∀ z ∈ e, z ∈ (F : Set E))
    (h0 : Finsupp.linearCombination ℝ barRow f = 0) : f = 0 := by
  by_contra hne
  have hsub : ↑f.support ⊆ twoSkeleton (F : Set E) (a.restrict F) := by
    rw [twoSkeleton_restrict hX a F]
    exact fun e he ↦ ⟨hB he, hF e he⟩
  exact stressSpace_ne_bot_iff.2 ⟨f, hne, hsub, h0⟩
    ((F.isFaceOf.polytopeSet hX).stressSpace_twoSkeleton_of_finrank_eq_two h2 _)

/-! ### Rows at a point -/

omit [Module ℝ E] in
/-- The row of a bar vanishes at every point off the bar. -/
theorem barRow_apply_of_notMem {e : Sym2 E} {p : E} (hp : p ∉ e) : barRow e p = 0 := by
  classical
  induction e using Sym2.ind with
  | h u v =>
    rw [Sym2.mem_iff, not_or] at hp
    rw [barRow_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right fun h ↦ hp.1 h.symm, ite_eq_right fun h ↦ hp.2 h.symm, add_zero]

/-- A combination of rows of bars missing `p` vanishes at `p`. -/
theorem linearCombination_barRow_apply_of_notMem {f : Sym2 E →₀ ℝ} {p : E}
    (h : ∀ e ∈ f.support, p ∉ e) : Finsupp.linearCombination ℝ barRow f p = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finsupp.smul_apply, barRow_apply_of_notMem (h e he), smul_zero]

/-- A combination of rows of bars with both endpoints in `S` is an equilibrium load on `S`. -/
theorem linearCombination_barRow_mem_eqLoads {f : Sym2 E →₀ ℝ} {S : Set E}
    (h : ∀ e ∈ f.support, ∀ z ∈ e, z ∈ S) : Finsupp.linearCombination ℝ barRow f ∈ eqLoads S := by
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun e he ↦ Submodule.smul_mem _ _ ?_
  have hS := h e (Finsupp.mem_support_iff.2 he)
  induction e using Sym2.ind with
  | h u v => exact barRow_mem_eqLoads (hS u (Sym2.mem_mk_left u v)) (hS v (Sym2.mem_mk_right u v))

/-! ### Equilibrium at a vertex with two stressed directions -/

/-- For distinct extreme points `a, b, c` of `P`, `α (c - a) + β (c - b) = 0` forces `α = β = 0`:
no three vertices are collinear. -/
private theorem eq_zero_of_smul_sub_add_smul_sub {P : Set E} {a b c : E}
    (ha : a ∈ Set.extremePoints ℝ P) (hb : b ∈ Set.extremePoints ℝ P)
    (hc : c ∈ Set.extremePoints ℝ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {α β : ℝ}
    (h : α • (c - a) + β • (c - b) = 0) : α = 0 ∧ β = 0 := by
  have hind : AffineIndependent ℝ ![a, b, c] :=
    affineIndependent_iff_not_collinear_set.2
      (not_collinear_of_mem_extremePoints ha hb hc hab hac hbc)
  have key := affineIndependent_iff.1 hind Finset.univ ![-α, -β, α + β]
    (by simp [Fin.sum_univ_three]; ring) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [← h]
      simp only [smul_sub, add_smul, neg_smul]
      abel)
  exact ⟨neg_eq_zero.1 (key 0 (Finset.mem_univ _)), neg_eq_zero.1 (key 1 (Finset.mem_univ _))⟩

/-- **Equilibrium at a vertex with two independent stressed directions.** Let `x, y, z` be distinct
extreme points of a set `P`, and `f` a function on bars supported on `s(x, y)` and `s(x, z)`. If
`∑ f_e ρ_e` vanishes at `x`, then `f = 0`: the value at `x` is `f_{xy} (x - y) + f_{xz} (x - z)`,
and the two directions are linearly independent. -/
theorem eq_zero_of_support_subset_pair {P : Set E} {x y z : E}
    (hx : x ∈ Set.extremePoints ℝ P) (hy : y ∈ Set.extremePoints ℝ P)
    (hz : z ∈ Set.extremePoints ℝ P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {f : Sym2 E →₀ ℝ} (hf : ↑f.support ⊆ ({s(x, y), s(x, z)} : Set (Sym2 E)))
    (h0 : Finsupp.linearCombination ℝ barRow f x = 0) : f = 0 := by
  classical
  have hne : s(x, y) ≠ s(x, z) := fun h ↦ hyz (Sym2.congr_right.1 h)
  have hsupp : f.support ⊆ {s(x, y), s(x, z)} := fun e he ↦ by simpa using hf he
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset f hsupp (fun e c ↦ c • barRow e) fun e _ ↦ zero_smul ℝ _,
    Finset.sum_pair hne] at h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, barRow_mk, Finsupp.single_apply, ite_true,
    ite_eq_right hxy.symm, ite_eq_right hxz.symm, add_zero] at h0
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_sub_add_smul_sub hy hz hx hyz hxy.symm hxz.symm h0
  ext e
  by_contra he
  rcases hf (Finsupp.mem_support_iff.2 he) with rfl | rfl
  exacts [he h1, he h2]

/-- **Equilibrium at a vertex of a triangle** (case A of the vertex-deletion lemma). Let `C ∋ x` be
a face of `X` with three vertices, and `f` supported on bars of `B_X` that contain `x` and lie in
`C`. If `∑ f_e ρ_e` vanishes at `x`, then `f = 0`: the bars of `f` go from `x` to the two other
vertices of `C` (`eq_zero_of_support_subset_pair`). -/
theorem eq_zero_of_ncard_extremePoints_eq_three {X : Set E} {a : ApexChoice X} (C : Face X)
    {x : E} (hxC : x ∈ Set.extremePoints ℝ (C : Set E))
    (h3 : (Set.extremePoints ℝ (C : Set E)).ncard = 3) {f : Sym2 E →₀ ℝ}
    (hB : ↑f.support ⊆ twoSkeleton X a) (hfx : ∀ e ∈ f.support, x ∈ e ∧ ∀ z ∈ e, z ∈ (C : Set E))
    (h0 : Finsupp.linearCombination ℝ barRow f x = 0) : f = 0 := by
  have h2 : (Set.extremePoints ℝ (C : Set E) \ {x}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_add_one hxC (Set.finite_of_ncard_ne_zero (by omega))
    omega
  obtain ⟨y, z, hyz, hyzs⟩ := Set.ncard_eq_two.1 h2
  have hy : y ∈ Set.extremePoints ℝ (C : Set E) \ {x} := hyzs ▸ Or.inl rfl
  have hz : z ∈ Set.extremePoints ℝ (C : Set E) \ {x} := hyzs ▸ Or.inr rfl
  refine eq_zero_of_support_subset_pair hxC hy.1 hz.1 (Ne.symm hy.2) (Ne.symm hz.2) hyz
    (fun e he ↦ ?_) h0
  obtain ⟨hxe, heC⟩ := hfx e he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  have hwx : w ≠ x := fun h ↦
    not_isDiag_of_mem_twoSkeleton (hB he) (Sym2.mk_isDiag_iff.2 h.symm)
  have hw : w ∈ Set.extremePoints ℝ (C : Set E) \ {x} := by
    refine ⟨?_, hwx⟩
    have hCf : IsFaceOf (C : Set E) X := C.isFaceOf
    rw [hCf.extremePoints_eq]
    exact ⟨heC w (Sym2.mem_mk_right x w),
      mem_extremePoints_of_mem_twoSkeleton (hB he) (Sym2.mem_mk_right x w)⟩
  rw [hyzs] at hw
  rcases hw with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

/-- In a polygon with three vertices, any two distinct vertices span an edge: in the cyclic
labelling `x₀, x₁, x₂`, any two indices are consecutive. -/
theorem isEdge_of_ncard_extremePoints_eq_three {C : Set E} (hC : PolytopeSet C)
    (h2 : finrank ℝ (vectorSpan ℝ C) = 2) (h3 : (Set.extremePoints ℝ C).ncard = 3) {p q : E}
    (hp : p ∈ Set.extremePoints ℝ C) (hq : q ∈ Set.extremePoints ℝ C) (hpq : p ≠ q) :
    IsEdge C p q := by
  obtain ⟨n, v, hinj, hrange, hedge⟩ := hC.exists_polygon_labelling h2
  have hn : n = 0 := by
    have := Set.ncard_range_of_injective hinj
    rw [hrange, h3, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  subst hn
  obtain ⟨i, rfl⟩ : p ∈ range v := hrange ▸ hp
  obtain ⟨j, rfl⟩ : q ∈ range v := hrange ▸ hq
  have key : ∀ i j : Fin (0 + 3), i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rw [hedge]
  rcases key i j fun h ↦ hpq (h ▸ rfl) with rfl | rfl
  · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩

end KalaiD5
