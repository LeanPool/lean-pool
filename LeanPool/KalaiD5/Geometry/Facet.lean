/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInterval

/-!
# Boundary points lie in facets

A *facet* of a polytope `Z` is a face of rank `rk Z - 1`. Since `rk Z = finrank (vectorSpan Z) + 1`
for nonempty `Z` (`Face.rank_eq_finrank_vectorSpan_add_one`), a facet is stated here as a face of
rank `Module.finrank ℝ (vectorSpan ℝ Z)`. For a single point `Z = {z}` the facet is `∅`.

In an arbitrary real vector space (no topology, no finite dimension):
* `Face.exists_le_rank_eq_finrank`: every proper face lies in a facet. Take a proper face `F ⊇ G` of
  maximal rank. If `rk Z - rk F ≥ 2`, the interval `[F, Z]` is the face poset of a polytope `Y`
  (`PolytopeSet.exists_orderIso_Icc`), and a vertex of `Y` gives a proper face of rank `rk F + 1`
  above `F`.
* `PolytopeSet.exists_facet_mem_of_not_core`: a point `b` of `Z` that is not a core point of `Z`
  relative to `aff Z` lies in a facet.

The second statement does not use separation. Instead,
for `b ∈ Z` the set `{x ∈ Z | ∃ ε > 0, b + ε • (b - x) ∈ Z}` of points whose segment through `b`
extends beyond `b` inside `Z` is a face of the convex set `Z` containing `b`
(`isFaceOf_setOf_add_smul_sub_mem`). If it is all of `Z`, then `b` is a core point: the
directions `k` with `b + t • k ∈ Z` for some `t > 0` are closed under addition and positive
scaling and contain `±(z - b)` for every `z ∈ Z`, hence contain `vectorSpan ℝ Z`. So if `b` is not
a core point this face is proper, and the first statement applies.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

/-- Every proper face `G` of a polytope `Z` lies in a facet, a face of rank
`rk Z - 1 = Module.finrank ℝ (vectorSpan ℝ Z)`. -/
theorem exists_le_rank_eq_finrank {Z : Set E} (hZ : PolytopeSet Z) (G : Face Z)
    (hG : (G : Set E) ≠ Z) :
    ∃ F : Face Z, G ≤ F ∧ F.rank = Module.finrank ℝ (vectorSpan ℝ Z) := by
  have := hZ.finite_face
  set T : Face Z := ⟨Z, IsFaceOf.self hZ.convex⟩
  have hZne : Z.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hG (subset_empty_iff.1 G.isFaceOf.isExtreme.subset)
  have hT : T.rank = Module.finrank ℝ (vectorSpan ℝ Z) + 1 :=
    rank_eq_finrank_vectorSpan_add_one T hZne
  -- A proper face above `G` of maximal rank.
  obtain ⟨F, ⟨hGF, hFZ⟩, hmax⟩ := Set.exists_max_image
    {F : Face Z | G ≤ F ∧ (F : Set E) ≠ Z} Face.rank (Set.toFinite _) ⟨G, le_rfl, hG⟩
  refine ⟨F, hGF, ?_⟩
  have hFT : F < T :=
    lt_of_le_of_ne F.isFaceOf.isExtreme.subset fun h ↦ hFZ (congrArg SetLike.coe h)
  have hlt := rank_strictMono hZ hFT
  by_contra hne
  -- Otherwise `rk Z - rk F ≥ 2`, and a vertex of the polytope `Y ≅ [F, Z]` gives a proper face of
  -- rank `rk F + 1` above `F`.
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hZ.exists_orderIso_Icc hFT.le
  have hTY := hΨ ⟨T, hFT.le, le_rfl⟩
  have hYne : Y.Nonempty := by
    obtain ⟨y, hy⟩ : ((Ψ ⟨T, hFT.le, le_rfl⟩ : Face Y) : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← rank_eq_zero_iff]
      change (Ψ ⟨T, hFT.le, le_rfl⟩).rank + F.rank = T.rank at hTY
      omega
    exact ⟨y, (Ψ _).isFaceOf.isExtreme.subset hy⟩
  obtain ⟨v, hv⟩ := hY.extremePoints_nonempty hYne
  set K : Face Y := ⟨{v}, convex_singleton v, isExtreme_singleton.2 hv⟩
  have hK : K.rank = 1 := (rank_eq_one_iff hY K).2 ⟨v, hv, rfl⟩
  have hH := hΨ (Ψ.symm K)
  rw [Ψ.apply_symm_apply, hK] at hH
  have hHZ : (((Ψ.symm K : Set.Icc F T) : Face Z) : Set E) ≠ Z := fun h ↦ by
    have hHT : ((Ψ.symm K : Set.Icc F T) : Face Z) = T := SetLike.coe_injective h
    rw [hHT] at hH
    omega
  have := hmax _ ⟨hGF.trans (Ψ.symm K).property.1, hHZ⟩
  omega

end Face

/-- Moving from `b ∈ P` towards `b + ε₁ • d ∈ P` stays in the convex set `P`. -/
private theorem add_smul_mem_of_le {P : Set E} (hP : Convex ℝ P) {b d : E} (hb : b ∈ P)
    {ε₁ ε : ℝ} (hε₁ : 0 < ε₁) (h : b + ε₁ • d ∈ P) (hε : 0 ≤ ε) (hle : ε ≤ ε₁) :
    b + ε • d ∈ P := by
  have := hP.add_smul_mem hb h (t := ε / ε₁) ⟨div_nonneg hε hε₁.le, (div_le_one hε₁).2 hle⟩
  rwa [smul_smul, div_mul_cancel₀ _ hε₁.ne'] at this

/-- For a point `b` of a convex set `P`, the points `x ∈ P` whose segment through `b` extends
beyond `b` inside `P` form a face of `P`. If `b ∈ P`, this face contains `b`. -/
theorem isFaceOf_setOf_add_smul_sub_mem {P : Set E} (hP : Convex ℝ P) (b : E) :
    IsFaceOf {x ∈ P | ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ P} P := by
  refine ⟨?_, ⟨fun x hx ↦ hx.1, ?_⟩⟩
  · -- Convexity: shrink both extensions to the smaller one and take the same convex combination.
    rintro x₁ ⟨hx₁, ε₁, hε₁, h₁⟩ x₂ ⟨hx₂, ε₂, hε₂, h₂⟩ a c ha hc hac
    have hb : b ∈ P := by
      have := hP h₁ hx₁ (a := (1 + ε₁)⁻¹) (b := ε₁ * (1 + ε₁)⁻¹) (by positivity) (by positivity)
        (by rw [← one_add_mul, mul_inv_cancel₀ (by positivity)])
      convert this using 1
      have h : (1 + ε₁)⁻¹ * (1 + ε₁) = 1 := inv_mul_cancel₀ (by positivity)
      linear_combination (norm := module) h • (-b)
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have h₁' := add_smul_mem_of_le hP hb hε₁ h₁ hε.le (min_le_left _ _)
    have h₂' := add_smul_mem_of_le hP hb hε₂ h₂ hε.le (min_le_right _ _)
    refine ⟨hP hx₁ hx₂ ha hc hac, ε, hε, ?_⟩
    convert hP h₁' h₂' ha hc hac using 1
    linear_combination (norm := module) hac • (-(1 + ε) • b)
  · -- Extremality: if `z ∈ (x₁, x₂)` extends beyond `b`, the point `b + ε • (b - z)` and `x₂`
    -- span a segment through a point beyond `b` on the line from `x₁` through `b`.
    rintro x₁ hx₁ x₂ hx₂ z ⟨hz, ε, hε, hp⟩ ⟨a, c, ha, hc, hac, rfl⟩
    obtain rfl : c = 1 - a := by linarith
    set D : ℝ := 1 + ε * (1 - a)
    have hD : 0 < D := by positivity
    refine ⟨hx₁, ε * a / D, by positivity, ?_⟩
    have hmem := hP hp hx₂ (a := D⁻¹) (b := ε * (1 - a) / D) (by positivity) (by positivity)
      (by field_simp; ring)
    convert hmem using 1
    have hDD : D⁻¹ * D = 1 := inv_mul_cancel₀ hD.ne'
    simp only [div_eq_mul_inv]
    linear_combination (norm := module) hDD • (-b)

/-- If every segment from a point of a convex set `P` through `b ∈ P` extends beyond `b` inside
`P`, then `b` is a core point of `P` relative to `aff P`: for every `k ∈ vectorSpan ℝ P` some
`b + t • k` with `t > 0` lies in `P`. -/
private theorem forall_vectorSpan_exists_add_smul_mem {P : Set E} (hP : Convex ℝ P) {b : E}
    (hb : b ∈ P) (h : ∀ z ∈ P, ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - z) ∈ P) :
    ∀ k ∈ vectorSpan ℝ P, ∃ t : ℝ, 0 < t ∧ b + t • k ∈ P := by
  -- The admissible directions are closed under addition and nonnegative scaling.
  set K : Set E := {k | ∃ t : ℝ, 0 < t ∧ b + t • k ∈ P}
  have hzero : (0 : E) ∈ K := ⟨1, one_pos, by simpa using hb⟩
  have hadd : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ + k₂ ∈ K := by
    rintro k₁ ⟨t₁, ht₁, h₁⟩ k₂ ⟨t₂, ht₂, h₂⟩
    set t := min t₁ t₂
    have ht : 0 < t := lt_min ht₁ ht₂
    have h₁' := add_smul_mem_of_le hP hb ht₁ h₁ ht.le (min_le_left _ _)
    have h₂' := add_smul_mem_of_le hP hb ht₂ h₂ ht.le (min_le_right _ _)
    refine ⟨t / 2, by positivity, ?_⟩
    convert hP h₁' h₂' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) using 1
    module
  have hsmul : ∀ k ∈ K, ∀ c : ℝ, 0 ≤ c → c • k ∈ K := by
    rintro k ⟨t, ht, hk⟩ c hc
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul]
      exact hzero
    refine ⟨t / c, by positivity, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ _ hc.ne']
  -- `vectorSpan ℝ P` is spanned by the `z - b`, and both `z - b` and `b - z` are admissible.
  intro k hk
  rw [vectorSpan_eq_span_vsub_set_right ℝ hb] at hk
  refine (Submodule.span_induction (p := fun k _ ↦ k ∈ K ∧ -k ∈ K) ?_ ⟨hzero, by simpa using hzero⟩
    (fun k₁ k₂ _ _ h₁ h₂ ↦ ⟨hadd _ h₁.1 _ h₂.1, by rw [neg_add]; exact hadd _ h₁.2 _ h₂.2⟩)
    (fun c k _ hk ↦ ?_) hk).1
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨1, one_pos, by simpa using hz⟩, ?_⟩
    obtain ⟨ε, hε, hz'⟩ := h z hz
    exact ⟨ε, hε, by simpa using hz'⟩
  · rcases le_or_gt 0 c with hc | hc
    · exact ⟨hsmul _ hk.1 c hc, by simpa [smul_neg] using hsmul _ hk.2 c hc⟩
    · exact ⟨by simpa using hsmul _ hk.2 (-c) (by linarith),
        by simpa using hsmul _ hk.1 (-c) (by linarith)⟩

/-- A point `b` of a polytope `Z` that is not a core point of `Z` relative to `aff Z` lies in a
facet of `Z`, a face of rank `rk Z - 1 = Module.finrank ℝ (vectorSpan ℝ Z)`. -/
theorem PolytopeSet.exists_facet_mem_of_not_core {Z : Set E} (hZ : PolytopeSet Z) {b : E}
    (hb : b ∈ Z) (hcore : ¬ ∀ k ∈ vectorSpan ℝ Z, ∃ t : ℝ, 0 < t ∧ b + t • k ∈ Z) :
    ∃ F : Face Z, b ∈ (F : Set E) ∧ F.rank = Module.finrank ℝ (vectorSpan ℝ Z) := by
  set G : Face Z := ⟨_, isFaceOf_setOf_add_smul_sub_mem hZ.convex b⟩
  have hbG : b ∈ (G : Set E) := ⟨hb, 1, one_pos, by simpa using hb⟩
  have hGZ : (G : Set E) ≠ Z := fun h ↦ hcore <|
    forall_vectorSpan_exists_add_smul_mem hZ.convex hb fun z hz ↦ (h.symm ▸ hz : z ∈ (G : Set E)).2
  obtain ⟨F, hGF, hF⟩ := Face.exists_le_rank_eq_finrank hZ G hGZ
  exact ⟨F, hGF hbG, hF⟩

end KalaiD5
