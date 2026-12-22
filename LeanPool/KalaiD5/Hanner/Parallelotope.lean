/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Hanner.Segments

/-!
# A centred centrally symmetric polytope is cut out by its polar representatives; `2d` facets

* `CentralAt.eq_setOf_forall_abs_le` for a full-dimensional
  polytope `P` centred at `0` and antipodal representatives `φ` of `polar P`,
  `P = {x | ∀ j, |φ j x| ≤ 1}`. It is `IsAntipodalReps.polar_eq` for `Q = polar P`, the bipolar
  theorem `PolytopeSet.polar_polar`, and injectivity of `Module.evalEquiv`.
* `CentralAt.hanner_of_natCard_facets_eq` a full-dimensional
  polytope centred at `0` with `2 * finrank` facets is `Hanner`. Rank duality gives `2d` vertices of
  the polar, whose `d` representatives form a basis of the dual; by the first result `P` is the sum
  `∑ [-uᵢ, uᵢ]` over the pulled-back dual basis, and `hannerIn_sum_segment` applies.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A full-dimensional centred centrally symmetric polytope is cut
out by antipodal representatives `φ` of the vertices of its polar:
`P = {x | ∀ j, |φ j x| ≤ 1}`. -/
theorem CentralAt.eq_setOf_forall_abs_le [FiniteDimensional ℝ E] {ι : Type*} {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {φ : ι → Module.Dual ℝ E}
    (hφ : IsAntipodalReps (polar P) φ) : P = {x | ∀ j, |φ j x| ≤ 1} := by
  have h1 := hφ.polar_eq (hP.polytopeSet_polar (hc.core_zero hP hfull))
  have h2 := hP.polar_polar (hc.center_mem hP.convex hfull.nonempty)
  ext x
  rw [← (Module.evalEquiv ℝ E).injective.mem_set_image, ← h2, h1]
  simp

/-- A point lies on the segment `[-v, v]` iff it is `t • v` with `|t| ≤ 1`. -/
private theorem mem_segment_neg_iff {v x : E} : x ∈ segment ℝ (-v) v ↔ ∃ t : ℝ, |t| ≤ 1 ∧ t • v
    = x := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨2 * s - 1, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, by rw [← h]; module⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, by rw [← h]; module⟩

/-- `t • v` lies on the segment `[-v, v]` iff `|t| ≤ 1`, for `v ≠ 0`. -/
private theorem smul_mem_segment_neg_iff {v : E} (hv : v ≠ 0) {t : ℝ} :
    t • v ∈ segment ℝ (-v) v ↔ |t| ≤ 1 := by
  rw [mem_segment_neg_iff]
  exact ⟨fun ⟨s, hs, h⟩ => (smul_left_injective ℝ hv h) ▸ hs, fun h => ⟨t, h, rfl⟩⟩

/-- The cube `{x | ∀ j, |u.repr x j| ≤ 1}` of a basis `u` is the sum of the segments
`[-u i, u i]`. -/
private theorem setOf_forall_abs_le_repr_eq_sum_segment {d : ℕ} (u : Basis (Fin d) ℝ E) :
    {x : E | ∀ j, |u.repr x j| ≤ 1} = ∑ i, segment ℝ (-u i) (u i) := by
  ext x
  rw [Set.mem_finsetSum]
  constructor
  · intro hx
    refine ⟨fun i => u.repr x i • u i, ?_, u.sum_repr x⟩
    intro i _
    exact (smul_mem_segment_neg_iff (u.ne_zero i)).2 (hx i)
  · rintro ⟨g, hg, rfl⟩ j
    choose t ht hgt using fun i => mem_segment_neg_iff.1 (hg (Finset.mem_univ i))
    have : g = fun i => t i • u i := funext fun i => (hgt i).symm
    subst this
    simp [map_sum, Finsupp.single_apply, ht j]

/-- A full-dimensional polytope centred at `0` in a space of
dimension `d` with exactly `2 d` facets is a Hanner polytope (a parallelotope). -/
theorem CentralAt.hanner_of_natCard_facets_eq [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (hm : Nat.card {G : Face P // G.rank = finrank ℝ E} = 2 * finrank ℝ E) : Hanner P := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hQc := centralAt_polar hc
  have hQfull := hP.fullDim_polar
  -- the polar has `2 d` vertices: rank duality for ranks `d` and `1`
  have hcount : (extremePoints ℝ (polar P)).ncard = 2 * finrank ℝ E := by
    rw [← PolytopeSet.natCard_rank_eq_one hQ, natCard_rank_polar hP h0 (j := finrank ℝ E) (k
      := 1) rfl, hm]
  have hne : polar P ≠ {0} := by
    intro h
    rw [h, extremePoints_singleton, Set.ncard_singleton] at hcount
    omega
  obtain ⟨S, hSfin, hS⟩ := hQc.exists_isAntipodalReps hQ hne
  have hSf : Finite S := hSfin.to_subtype
  have hcard : Nat.card S = finrank ℝ E := by
    have hr : Set.range ((↑) : S → Module.Dual ℝ E) = S := Subtype.range_coe
    have hf : (Set.range ((↑) : S → Module.Dual ℝ E)).Finite := by rw [hr]; exact hSfin
    rw [hS.extremePoints_eq, Set.ncard_union_eq hS.disjoint hf hf.neg, Set.ncard_neg, hr,
      ← Nat.card_coe_set_eq] at hcount
    omega
  -- reindex the representatives by `Fin d`
  let e : S ≃ Fin (finrank ℝ E) := Finite.equivFinOfCardEq hcard
  let φ : Fin (finrank ℝ E) → Module.Dual ℝ E := fun i => (e.symm i : Module.Dual ℝ E)
  have hrange : Set.range φ = Set.range ((↑) : S → Module.Dual ℝ E) :=
    e.symm.surjective.range_comp _
  have hφ : IsAntipodalReps (polar P) φ :=
    { injective := Subtype.coe_injective.comp e.symm.injective
      extremePoints_eq := by rw [hrange]; exact hS.extremePoints_eq
      disjoint := by rw [hrange]; exact hS.disjoint }
  -- they span the dual, so they form a basis
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    rw [hrange]; exact hS.span_eq_top hQ hQfull
  have hli : LinearIndependent ℝ φ := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_top,
      Subspace.dual_finrank_eq]
    simp
  let B : Basis (Fin (finrank ℝ E)) ℝ (Module.Dual ℝ E) := Basis.mk hli (by rw [hspan])
  let u : Basis (Fin (finrank ℝ E)) ℝ E := B.dualBasis.map (Module.evalEquiv ℝ E).symm
  have hrepr : ∀ x j, u.repr x j = φ j x := fun x j => by
    simp [u, B, Basis.dualBasis_repr]
  have hP' : P = {x | ∀ j, |u.repr x j| ≤ 1} := by
    rw [hc.eq_setOf_forall_abs_le hP hfull hφ]
    simp only [hrepr]
  rw [Hanner, hP', setOf_forall_abs_le_repr_eq_sum_segment u]
  have := hannerIn_sum_segment u u.linearIndependent
  rwa [u.span_eq] at this

end KalaiD5
