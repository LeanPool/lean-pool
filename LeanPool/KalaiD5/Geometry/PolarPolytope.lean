/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Polar

/-!
# The polar of a polytope is a polytope

Let `V ⊆ E` be finite and such that every nonzero functional is positive somewhere on `V`, and let
`Q = {ℓ ∈ E* | ℓ v ≤ 1 for v ∈ V}`. A *basic point* of `Q` is an `ℓ ∈ Q` whose active points
`{v ∈ V | ℓ v = 1}` span `E`. Basic points are determined by their active sets, so there are
finitely many. Every other `ℓ ∈ Q` is a convex combination of two points of `Q` with strictly
more active points: choose `μ ≠ 0` vanishing on the active points and push `ℓ` along `±μ` to the
first new active point. Induction on the number of inactive points gives `Q = conv (basic points)`
(`polytopeSet_setOf_le_one`). This is the H-to-V half of Minkowski–Weyl for `Q`; it uses no
topology and no separation.

For a polytope `X` with core point `0`, `X° = Q` for `V = vert X` (`polar_convexHull`), and the
positivity hypothesis is the core point property (`PolytopeSet.exists_pos_of_core`), so `X°` is
a polytope (`PolytopeSet.polytopeSet_polar`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nonzero functional is positive at some vertex of a polytope with core point `0`. -/
theorem PolytopeSet.exists_pos_of_core {X : Set E} (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {μ : Module.Dual ℝ E} (hμ : μ ≠ 0) :
    ∃ v ∈ Set.extremePoints ℝ X, 0 < μ v := by
  obtain ⟨x, hx⟩ : ∃ x, μ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hμ (LinearMap.ext h)
  obtain ⟨y, hy⟩ : ∃ y, 0 < μ y := by
    rcases hx.lt_or_gt with h | h
    · exact ⟨-x, by rw [map_neg]; linarith⟩
    · exact ⟨x, h⟩
  obtain ⟨t, ht, hty⟩ := h0 y
  by_contra hneg
  push Not at hneg
  rw [← hX.convexHull_extremePoints] at hty
  have hle : μ (t • y) ≤ 0 :=
    convexHull_min (t := {z | μ z ≤ 0}) hneg (convex_halfSpace_le μ.isLinear 0) hty
  rw [map_smul, smul_eq_mul] at hle
  nlinarith

/-- The push step of the basic-point argument. If `ℓ ≤ 1` on the finite set `V`, `μ` vanishes on
the active points of `ℓ` and `μ w > 0` for some `w ∈ V`, then `ℓ + s μ` for the first `s > 0`
making a new point active stays `≤ 1` on `V`, keeps the old active points, and activates a new
point. -/
private theorem exists_push {V : Set E} (hV : V.Finite) {ℓ μ : Module.Dual ℝ E}
    (hℓ : ∀ v ∈ V, ℓ v ≤ 1) (hμ : ∀ v ∈ V, ℓ v = 1 → μ v = 0) {w : E} (hw : w ∈ V)
    (hμw : 0 < μ w) :
    ∃ s : ℝ, 0 < s ∧ (∀ v ∈ V, (ℓ + s • μ) v ≤ 1) ∧ (∀ v ∈ V, ℓ v = 1 → (ℓ + s • μ) v = 1) ∧
      ∃ u ∈ V, ℓ u ≠ 1 ∧ (ℓ + s • μ) u = 1 := by
  classical
  have happ : ∀ (s : ℝ) (v : E), (ℓ + s • μ) v = ℓ v + s * μ v := fun s v ↦ by
    simp [smul_eq_mul]
  set W := hV.toFinset.filter (fun v ↦ 0 < μ v)
  have hW : W.Nonempty := ⟨w, by simp [W, hw, hμw]⟩
  obtain ⟨u, hu, hmin⟩ := W.exists_min_image (fun v ↦ (1 - ℓ v) / μ v) hW
  simp only [W, Finset.mem_filter, Set.Finite.mem_toFinset] at hu hmin
  have hu1 : ℓ u ≠ 1 := fun h ↦ (hμ u hu.1 h ▸ hu.2).false
  have hlt : ℓ u < 1 := lt_of_le_of_ne (hℓ u hu.1) hu1
  set s := (1 - ℓ u) / μ u
  have hs : 0 < s := div_pos (by linarith) hu.2
  refine ⟨s, hs, fun v hv ↦ ?_, fun v hv h1 ↦ ?_, u, hu.1, hu1, ?_⟩
  · rw [happ]
    rcases lt_or_ge 0 (μ v) with hμv | hμv
    · have := hmin v ⟨hv, hμv⟩
      rw [le_div_iff₀ hμv] at this
      linarith
    · nlinarith [hℓ v hv]
  · rw [happ, hμ v hv h1, h1]
    ring
  · rw [happ, show s * μ u = 1 - ℓ u from div_mul_cancel₀ _ hu.2.ne']
    ring

/-- H-to-V for a bounded polyhedron in `E*`: if `V ⊆ E` is finite and every nonzero functional is
positive somewhere on `V`, then `{ℓ | ℓ ≤ 1 on V}` is the convex hull of its finitely many basic
points, those whose active points `{v ∈ V | ℓ v = 1}` span `E`. -/
theorem polytopeSet_setOf_le_one [FiniteDimensional ℝ E] {V : Set E} (hV : V.Finite)
    (hpos : ∀ μ : Module.Dual ℝ E, μ ≠ 0 → ∃ v ∈ V, 0 < μ v) :
    PolytopeSet {ℓ : Module.Dual ℝ E | ∀ v ∈ V, ℓ v ≤ 1} := by
  classical
  set Q := {ℓ : Module.Dual ℝ E | ∀ v ∈ V, ℓ v ≤ 1}
  set B := {ℓ ∈ Q | Submodule.span ℝ {v ∈ V | ℓ v = 1} = ⊤}
  -- Basic points are determined by their active sets, so there are finitely many.
  have hB : B.Finite := by
    refine Set.Finite.of_finite_image (f := fun ℓ ↦ {v ∈ V | ℓ v = 1}) ?_ ?_
    · exact hV.finite_subsets.subset (by rintro _ ⟨ℓ, -, rfl⟩; exact sep_subset _ _)
    · intro ℓ hℓ ℓ' hℓ' h
      refine LinearMap.ext_on hℓ.2 fun v hv ↦ ?_
      have hv' : v ∈ {v ∈ V | ℓ' v = 1} := by
        rw [← show {v ∈ V | ℓ v = 1} = {v ∈ V | ℓ' v = 1} from h]
        exact hv
      rw [hv.2, hv'.2]
  -- Induction on the number of inactive points.
  have hsub : Q ⊆ convexHull ℝ B := by
    intro ℓ hℓ
    induction hn : (hV.toFinset.filter (fun v ↦ ℓ v ≠ 1)).card using Nat.strong_induction_on
      generalizing ℓ with
    | _ n ih =>
    by_cases hspan : Submodule.span ℝ {v ∈ V | ℓ v = 1} = ⊤
    · exact subset_convexHull ℝ B ⟨hℓ, hspan⟩
    obtain ⟨μ, hμ0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
    have hμA : ∀ v ∈ V, ℓ v = 1 → μ v = 0 := fun v hv h1 ↦ hker (Submodule.subset_span ⟨hv, h1⟩)
    have hμA' : ∀ v ∈ V, ℓ v = 1 → (-μ) v = 0 := fun v hv h1 ↦ by
      rw [LinearMap.neg_apply, hμA v hv h1, neg_zero]
    obtain ⟨w₁, hw₁, hμw₁⟩ := hpos μ hμ0
    obtain ⟨w₂, hw₂, hμw₂⟩ := hpos (-μ) (neg_ne_zero.2 hμ0)
    obtain ⟨s₁, hs₁, hQ₁, hA₁, u₁, hu₁, hu₁', hu₁''⟩ := exists_push hV hℓ hμA hw₁ hμw₁
    obtain ⟨s₂, hs₂, hQ₂, hA₂, u₂, hu₂, hu₂', hu₂''⟩ := exists_push hV hℓ hμA' hw₂ hμw₂
    have hcard : ∀ ℓ' : Module.Dual ℝ E, (∀ v ∈ V, ℓ v = 1 → ℓ' v = 1) →
        (∃ u ∈ V, ℓ u ≠ 1 ∧ ℓ' u = 1) →
        (hV.toFinset.filter (fun v ↦ ℓ' v ≠ 1)).card < n := by
      rintro ℓ' hA ⟨u, hu, hu', hu''⟩
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨u, ?_, ?_⟩)
      · intro v
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact fun ⟨hv, hv'⟩ ↦ ⟨hv, fun h ↦ hv' (hA v hv h)⟩
      · simp [hu, hu']
      · simp [hu'']
    have h₁ := ih _ (hcard _ hA₁ ⟨u₁, hu₁, hu₁', hu₁''⟩) hQ₁ rfl
    have h₂ := ih _ (hcard _ hA₂ ⟨u₂, hu₂, hu₂', hu₂''⟩) hQ₂ rfl
    have hsum : 0 < s₁ + s₂ := by positivity
    have hw : s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hsum.ne']
      ring
    have hcomb : (s₂ / (s₁ + s₂)) • (ℓ + s₁ • μ) + (s₁ / (s₁ + s₂)) • (ℓ + s₂ • -μ) = ℓ := by
      calc _ = (s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂)) • ℓ +
            (s₂ / (s₁ + s₂) * s₁ - s₁ / (s₁ + s₂) * s₂) • μ := by module
        _ = ℓ := by
          rw [hw, show s₂ / (s₁ + s₂) * s₁ - s₁ / (s₁ + s₂) * s₂ = 0 by ring, one_smul,
            zero_smul, add_zero]
    rw [← hcomb]
    exact convex_convexHull ℝ B h₁ h₂ (by positivity) (by positivity) hw
  refine ⟨hB.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact Subset.antisymm hsub (convexHull_min (fun ℓ hℓ ↦ hℓ.1) (convex_polar V))

/-- The polar of a polytope with core point `0` is a polytope. -/
theorem PolytopeSet.polytopeSet_polar [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) : PolytopeSet (polar X) := by
  have hQ : polar X = {ℓ : Module.Dual ℝ E | ∀ v ∈ Set.extremePoints ℝ X, ℓ v ≤ 1} :=
    hX.polar_eq
  rw [hQ]
  exact polytopeSet_setOf_le_one hX.extremePoints_finite fun μ hμ ↦ hX.exists_pos_of_core h0 hμ

end KalaiD5
