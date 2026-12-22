/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.LocalGeometry.OneDependenceEdges

/-!
# Orientation, polar edges and the cube interval at a full facet

Let `Q` be a full-dimensional polytope centred at `0`, so `0` is a core point
(`CentralAt.core_zero`) and `G ↦ G^◇` is the face anti-isomorphism `polarFaceEquiv`.

* the full facet orientation lemma. (a) Representatives can be oriented into a full facet `F`
  (`IsAntipodalReps.exists_forall_mem_of_isFullFacet`), and then `V(F) = {v i}`
  (`IsAntipodalReps.extremePoints_eq_range_of_forall_mem`). (b) Every facet `G` has a dual vertex
  `φ_G` with `G^◇ = {φ_G}` (`CentralAt.exists_polarFace_eq_singleton`). (c) `ev_v φ = 1` iff
  `F^◇ = {φ}` (`IsAntipodalReps.evalMap_eq_one_iff`).
* the full facet polar edges lemma. For a facet `R` of `F` (a ridge of `Q` inside `F`) the polar
  face
  `R^◇` is the edge `[φ_F, ψ_R]` of `Q°` (`CentralAt.exists_polarFace_eq_segment`,
  `CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment`,
  `CentralAt.polarFace_eq_segment_of_ridge_neighbour`). For `x ∈ F`, `ψ_R x = 1` iff `x ∈ R`
  (`CentralAt.apply_eq_one_iff_of_polarFace_eq_segment`); in the cube section `ev_v ψ_R - ev_v φ_F`
  is `≤ 0` and is `< 0` exactly on the vertices of `F` not in `R`
  (`IsAntipodalReps.evalMap_sub_apply_nonpos`, `IsAntipodalReps.evalMap_sub_apply_neg_iff`,
  `PolytopeSet.nonempty_extremePoints_diff`). The edges of `Q°` at `φ_F` correspond to the facets
  of `F` (`CentralAt.isEdge_polar_iff`, `CentralAt.natCard_isEdge_polar`).
* the cube interval theorem. For facets `R j` (`j ∈ κ`) of `F` with pairwise disjoint `D_j = V(F) ∖
  V(R j)`
  and `R j^◇ = [φ, ψ j]`, put `A(t) = φ + ∑ t j (ψ j - φ)`. (a) The `δ_j = ev_v (ψ j - φ)` and the
  `ψ j - φ` are linearly independent (`IsAntipodalReps.linearIndependent_evalMap_sub`,
  `IsAntipodalReps.linearIndependent_sub`, `CentralAt.linearIndependent_sub`). Step 1: the line
  through an edge `R^◇` meets `Q°` in that edge (`CentralAt.add_smul_sub_mem_polar_iff`,
  `IsAntipodalReps.one_add_smul_mem_Icc_iff`), and `A(t) ∈ Q°` iff `t ∈ [0, 1]^κ`
  (`IsAntipodalReps.add_sum_apply_of_notMem`, `IsAntipodalReps.add_sum_apply_of_forall_mem`,
  `IsAntipodalReps.add_sum_mem_polar_iff`). Steps 2–3, (b) and the first claim of (c): if
  `E₀ = ⋂ j, R j` has rank `d - |κ|`, then `E₀^◇ = A([0, 1]^κ)`
  (`IsAntipodalReps.polarFace_eq_image_Icc`, `IsAntipodalReps.image_evalMap_polarFace`,
  `CentralAt.polarFace_eq_image_Icc`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {Q : Set E} {v : ι → E}
  {F : Face Q} {φ ψ : Module.Dual ℝ E}

/-! ### Orientation at a full facet -/

/-- A face of rank `finrank E` of a full-dimensional set is not the whole set, whose rank is
`finrank E + 1`. -/
private theorem coe_ne_of_rank_eq [FiniteDimensional ℝ E] (hfull : FullDim Q) {G : Face Q}
    (hG : G.rank = finrank ℝ E) : (G : Set E) ≠ Q := by
  intro hGQ
  have hne : (G : Set E).Nonempty := by rw [hGQ]; exact hfull.nonempty
  rw [Face.rank_eq_finrank_vectorSpan_add_one G hne, hGQ, ← direction_affineSpan, hfull,
    AffineSubspace.direction_top, finrank_top] at hG
  omega

/-- Part (a): representatives can be oriented into a full facet. -/
theorem IsAntipodalReps.exists_forall_mem_of_isFullFacet (h : IsAntipodalReps Q v)
    (hF : IsFullFacet F) :
    ∃ w : ι → E, IsAntipodalReps Q w ∧ (∀ i, w i ∈ (F : Set E)) ∧
      ∀ i, w i = v i ∨ w i = -v i := by
  refine ⟨fun i ↦ signVec v F i • v i, h.signFlip (signVec_eq_one_or_eq_neg_one v F),
    h.signVec_smul_mem hF, fun i ↦ ?_⟩
  rcases signVec_eq_one_or_eq_neg_one v F i with h1 | h1 <;> simp [h1]

/-- Part (a): if every `v i` lies in a full facet `F`, then the vertices of
`F` are exactly the `v i`. -/
theorem IsAntipodalReps.extremePoints_eq_range_of_forall_mem [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hF : F.rank = finrank ℝ E) (hvF : ∀ i, v i ∈ (F : Set E)) :
    extremePoints ℝ (F : Set E) = Set.range v := by
  have hFQ := coe_ne_of_rank_eq hfull hF
  have hext : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  rw [hext, h.extremePoints_eq]
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro x ⟨hxF, hx | ⟨i, hi⟩⟩
    · exact hx
    · exact absurd (hc.eq_of_mem_of_neg_mem F.isFaceOf (hvF i)
        (by rw [hi, neg_neg]; exact hxF)) hFQ
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨hvF i, Or.inl ⟨i, rfl⟩⟩

/-- Part (b): every facet `G` of `Q` has a dual vertex `φ`, a vertex of `Q°`,
with `G^◇ = {φ}` and `G = {x ∈ Q | φ x = 1}`. -/
theorem CentralAt.exists_polarFace_eq_singleton [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {G : Face Q} (hG : G.rank = finrank ℝ E) :
    ∃ φ : Module.Dual ℝ E, polarFace Q (G : Set E) = {φ} ∧ φ ∈ extremePoints ℝ (polar Q) ∧
      (G : Set E) = {x ∈ Q | φ x = 1} := by
  have h0 := hc.core_zero hQ hfull
  have hrank := rank_add_rank_polarFaceEquiv hQ h0 G
  have h1 : (OrderDual.ofDual (polarFaceEquiv hQ h0 G)).rank = 1 := by omega
  obtain ⟨φ, hφ, hGd⟩ := (Face.rank_eq_one_iff (hQ.polytopeSet_polar h0) _).1 h1
  have hpf : polarFace Q (G : Set E) = {φ} := hGd
  refine ⟨φ, hpf, hφ, ?_⟩
  have h2 : copolarFace Q (polarFace Q (G : Set E)) = G := copolarFace_polarFace hQ h0 G.isFaceOf
  rw [hpf] at h2
  refine h2.symm.trans ?_
  ext x
  simp [copolarFace]

/-- Part (c): for representatives `v` inside the full facet `F`,
`ev_v φ = 1` iff `F^◇ = {φ}`. -/
theorem IsAntipodalReps.evalMap_eq_one_iff [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hvF : ∀ i, v i ∈ (F : Set E)) :
    CubeSection.evalMap v φ = 1 ↔ polarFace Q (F : Set E) = {φ} := by
  obtain ⟨φF, hpf, -, hFφ⟩ := CentralAt.exists_polarFace_eq_singleton hQ hc hfull hF
  rw [hpf]
  constructor
  · intro hφ
    have hfF : IsFullFacet F := (h.isFullFacet_iff F).2 ⟨hF, fun i ↦ Or.inl (hvF i)⟩
    have hσ : signVec v F = 1 := funext fun i ↦ signVec_of_mem (hvF i)
    have hlevel : (F : Set E) = {x ∈ Q | φ x = 1} := by
      rw [h.coe_eq_signHull hQ hc hfull hfF, hσ]
      exact h.signHull_eq_level hQ (fun _ ↦ Or.inl rfl) hφ
    have hφ1 : ∀ i, φ (v i) = 1 := fun i ↦ by
      rw [← CubeSection.evalMap_apply, hφ]; rfl
    have hmem : φ ∈ polarFace Q (F : Set E) := by
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [h.polar_eq hQ]
        intro i
        rw [hφ1, abs_one]
      · rw [hlevel] at hx
        exact hx.2
    rw [hpf] at hmem
    rw [Set.mem_singleton_iff.1 hmem]
  · intro hφ
    have hφF : φ = φF := (Set.singleton_eq_singleton_iff.1 hφ).symm
    subst hφF
    funext i
    have : v i ∈ {x ∈ Q | φ x = 1} := hFφ ▸ hvF i
    exact this.2

/-! ### Polar edges at a full facet -/

section PolarEdges

variable {R : Face Q}

/-- If `G^◇ ⊆ R^◇` for faces `R`, `G` of a polytope with core point `0`, then `R ≤ G`. -/
private theorem le_of_polarFace_subset (hQ : PolytopeSet Q)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q) {G : Face Q}
    (h : polarFace Q (G : Set E) ⊆ polarFace Q (R : Set E)) : R ≤ G := by
  have h1 := copolarFace_anti Q h
  have e₁ : copolarFace Q (polarFace Q (G : Set E)) = G := copolarFace_polarFace hQ h0 G.isFaceOf
  have e₂ : copolarFace Q (polarFace Q (R : Set E)) = R := copolarFace_polarFace hQ h0 R.isFaceOf
  rw [e₁, e₂] at h1
  exact h1

/-- `G ↦ G^◇` is injective on the faces of a polytope with core point `0`. -/
private theorem eq_of_polarFace_eq (hQ : PolytopeSet Q)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q) {G : Face Q}
    (h : polarFace Q (R : Set E) = polarFace Q (G : Set E)) : R = G :=
  le_antisymm (le_of_polarFace_subset hQ h0 h.ge) (le_of_polarFace_subset hQ h0 h.le)

/-- The vertices of the polar face `R^◇` are the vertices of `Q°` that lie in it. -/
private theorem extremePoints_polarFace_eq :
    extremePoints ℝ (polarFace Q (R : Set E)) =
      polarFace Q (R : Set E) ∩ extremePoints ℝ (polar Q) :=
  (isFaceOf_polarFace R.isFaceOf.isExtreme.subset).extremePoints_eq

/-- The rank of `R^◇` is `d + 1 - rk R`. -/
private theorem rank_polarFace_eq [FiniteDimensional ℝ E] (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {k : ℕ} (hk : R.rank + k = finrank ℝ E + 1) :
    (OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) R)).rank = k := by
  have := rank_add_rank_polarFaceEquiv hQ (hc.core_zero hQ hfull) R
  omega

/-- Every face `H` of `Q°` is `R^◇` for a face `R` of `Q`, of rank `d + 1 - rk H`. -/
private theorem exists_polarFace_eq_coe [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (H : Face (polar Q)) :
    ∃ R : Face Q, polarFace Q (R : Set E) = H ∧ R.rank + H.rank = finrank ℝ E + 1 := by
  have h0 := hc.core_zero hQ hfull
  obtain ⟨R, hR⟩ := (polarFaceEquiv hQ h0).surjective (OrderDual.toDual H)
  refine ⟨R, congrArg (fun K : (Face (polar Q))ᵒᵈ ↦
    ((OrderDual.ofDual K : Face (polar Q)) : Set (Module.Dual ℝ E))) hR, ?_⟩
  have := rank_add_rank_polarFaceEquiv hQ h0 R
  rw [hR] at this
  exact this

/-- A segment `[φ, ψ]` with `ψ ≠ φ` determines `ψ`. -/
private theorem eq_of_segment_eq {ψ' : Module.Dual ℝ E} (h : segment ℝ φ ψ = segment ℝ φ ψ')
    (hψ : ψ ≠ φ) : ψ = ψ' := by
  have : ψ ∈ extremePoints ℝ (segment ℝ φ ψ') := by
    rw [← h, extremePoints_segment]
    exact Or.inr rfl
  rw [extremePoints_segment] at this
  exact this.resolve_left hψ

/-- The dual vertex `φ` of a facet `G` with `G^◇ = {φ}` is a vertex of `Q°`. -/
private theorem mem_extremePoints_polar_of_polarFace_eq_singleton [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {G : Face Q}
    (hG : G.rank = finrank ℝ E) (hφ : polarFace Q (G : Set E) = {φ}) :
    φ ∈ extremePoints ℝ (polar Q) := by
  obtain ⟨φ', h1, h2, -⟩ := CentralAt.exists_polarFace_eq_singleton hQ hc hfull hG
  rw [h1] at hφ
  rw [← Set.singleton_eq_singleton_iff.1 hφ]
  exact h2

/-- Every vertex `ψ` of `Q°` is the dual vertex of a facet `G` of `Q`. -/
private theorem exists_face_of_mem_extremePoints_polar [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hψ : ψ ∈ extremePoints ℝ (polar Q)) :
    ∃ G : Face Q, G.rank = finrank ℝ E ∧ polarFace Q (G : Set E) = {ψ} ∧
      (G : Set E) = {x ∈ Q | ψ x = 1} := by
  have h0 := hc.core_zero hQ hfull
  have hH : IsFaceOf {ψ} (polar Q) :=
    ⟨convex_singleton ψ, isExtreme_singleton.2 hψ⟩
  obtain ⟨G, hG, hrank⟩ := exists_polarFace_eq_coe hQ hc hfull ⟨{ψ}, hH⟩
  have hH1 : (⟨{ψ}, hH⟩ : Face (polar Q)).rank = 1 :=
    (Face.rank_eq_one_iff (hQ.polytopeSet_polar h0) _).2 ⟨ψ, hψ, rfl⟩
  refine ⟨G, by omega, hG, ?_⟩
  have h2 : copolarFace Q (polarFace Q (G : Set E)) = G := copolarFace_polarFace hQ h0 G.isFaceOf
  have hH' : ((⟨{ψ}, hH⟩ : Face (polar Q)) : Set (Module.Dual ℝ E)) = {ψ} := rfl
  rw [hG, hH'] at h2
  refine h2.symm.trans ?_
  ext x
  simp [copolarFace]

/-- Part (a): for a facet `R` of a facet `F` with `F^◇ = {φ}`, the polar face
`R^◇` is an edge `[φ, ψ]` of `Q°`. -/
theorem CentralAt.exists_polarFace_eq_segment [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hφ : polarFace Q (F : Set E) = {φ}) :
    ∃ ψ : Module.Dual ℝ E, polarFace Q (R : Set E) = segment ℝ φ ψ := by
  have h0 := hc.core_zero hQ hfull
  have hrank := rank_polarFace_eq hQ hc hfull (R := R) (k := 2) (by omega)
  obtain ⟨a, -, b, -, -, hab⟩ := (Face.rank_eq_two_iff (hQ.polytopeSet_polar h0) _).1 hrank
  have hab' : polarFace Q (R : Set E) = segment ℝ a b := hab
  have hφext := mem_extremePoints_polar_of_polarFace_eq_singleton hQ hc hfull hF hφ
  have hφR : φ ∈ polarFace Q (R : Set E) :=
    polarFace_anti Q (show (R : Set E) ⊆ F from hRF) (by rw [hφ]; exact mem_singleton φ)
  have hφe : φ ∈ extremePoints ℝ (polarFace Q (R : Set E)) := by
    rw [extremePoints_polarFace_eq]
    exact ⟨hφR, hφext⟩
  rw [hab', extremePoints_segment] at hφe
  rcases hφe with rfl | rfl
  · exact ⟨b, hab'⟩
  · exact ⟨a, by rw [hab', segment_symm]⟩

/-- Part (a): in `R^◇ = [φ, ψ]`, the point `ψ` is a vertex of `Q°` other than
`φ`. -/
theorem CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hR : R.rank + 1 = finrank ℝ E)
    (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ) :
    ψ ∈ extremePoints ℝ (polar Q) ∧ ψ ≠ φ := by
  have hrank := rank_polarFace_eq hQ hc hfull (R := R) (k := 2) (by omega)
  refine ⟨?_, fun h ↦ ?_⟩
  · have hψe : ψ ∈ extremePoints ℝ (polarFace Q (R : Set E)) := by
      rw [hψ, extremePoints_segment]
      exact Or.inr rfl
    rw [extremePoints_polarFace_eq] at hψe
    exact hψe.2
  · have := (Face.rank_eq_two_iff_of_coe_eq_segment
      (OrderDual.ofDual (polarFaceEquiv hQ (hc.core_zero hQ hfull) R)) hψ).1 hrank
    exact this h.symm

/-- Part (a): if `G ≠ F` is a facet of `Q` containing the ridge `R` of `F`
and `G^◇ = {ψ}`, then `R^◇ = [φ, ψ]`. -/
theorem CentralAt.polarFace_eq_segment_of_ridge_neighbour [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hφ : polarFace Q (F : Set E) = {φ})
    {G : Face Q} (hG : G.rank = finrank ℝ E) (hRG : R ≤ G) (hGF : G ≠ F)
    (hψG : polarFace Q (G : Set E) = {ψ}) : polarFace Q (R : Set E) = segment ℝ φ ψ := by
  obtain ⟨ψ', hψ'⟩ := CentralAt.exists_polarFace_eq_segment hQ hc hfull hF hR hRF hφ
  have hψext := mem_extremePoints_polar_of_polarFace_eq_singleton hQ hc hfull hG hψG
  have hψR : ψ ∈ polarFace Q (R : Set E) :=
    polarFace_anti Q (show (R : Set E) ⊆ G from hRG) (by rw [hψG]; exact mem_singleton ψ)
  have hψe : ψ ∈ extremePoints ℝ (polarFace Q (R : Set E)) := by
    rw [extremePoints_polarFace_eq]
    exact ⟨hψR, hψext⟩
  rw [hψ', extremePoints_segment] at hψe
  have hne : ψ ≠ φ := by
    rintro rfl
    exact hGF (eq_of_polarFace_eq hQ (hc.core_zero hQ hfull) (hψG.trans hφ.symm))
  rcases hψe with h | h
  · exact absurd h hne
  · rw [hψ', h]

/-- Part (b): for `x ∈ F`, `ψ x = 1` iff `x ∈ R`, where `R^◇ = [φ, ψ]`. -/
theorem CentralAt.apply_eq_one_iff_of_polarFace_eq_segment [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hφ : polarFace Q (F : Set E) = {φ})
    (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ) {x : E} (hx : x ∈ (F : Set E)) :
    ψ x = 1 ↔ x ∈ (R : Set E) := by
  have h0 := hc.core_zero hQ hfull
  have hψR : ψ ∈ polarFace Q (R : Set E) := by rw [hψ]; exact right_mem_segment ℝ φ ψ
  refine ⟨fun hx1 ↦ ?_, fun hxR ↦ hψR.2 x hxR⟩
  obtain ⟨hψext, hψφ⟩ := CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment hQ hc hfull hR hψ
  obtain ⟨G, hG, hGψ, hGc⟩ := exists_face_of_mem_extremePoints_polar hQ hc hfull hψext
  have hRG : R ≤ G :=
    le_of_polarFace_subset hQ h0 (by rw [hGψ]; exact singleton_subset_iff.2 hψR)
  have hFG : F ≠ G := by
    intro h
    rw [← h, hφ] at hGψ
    exact hψφ (Set.singleton_eq_singleton_iff.1 hGψ).symm
  have hinter := Face.coe_inter_eq_of_rank_eq_add_one hQ hRF hRG (by omega) (by omega) hFG
  have hxFG : x ∈ (F : Set E) ∩ (G : Set E) :=
    ⟨hx, by rw [hGc]; exact ⟨F.isFaceOf.isExtreme.subset hx, hx1⟩⟩
  rw [hinter] at hxFG
  exact hxFG

/-- If `ev_v φ = 1`, the `i`-th coordinate of `ev_v (ψ - φ)` is `ψ (v i) - 1`. -/
private theorem evalMap_sub_apply_eq (hφ' : CubeSection.evalMap v φ = 1) (i : ι) :
    CubeSection.evalMap v (ψ - φ) i = ψ (v i) - 1 := by
  have h1 : φ (v i) = 1 := by rw [← CubeSection.evalMap_apply, hφ']; rfl
  rw [CubeSection.evalMap_apply, LinearMap.sub_apply, h1]

/-- Part (b): in the cube section, `ev_v (ψ - φ) ≤ 0`, where `R^◇ = [φ, ψ]` and
`ev_v φ = 1`. -/
theorem IsAntipodalReps.evalMap_sub_apply_nonpos (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ' : CubeSection.evalMap v φ = 1) (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ) (i : ι) :
    CubeSection.evalMap v (ψ - φ) i ≤ 0 := by
  have hψR : ψ ∈ polarFace Q (R : Set E) := by rw [hψ]; exact right_mem_segment ℝ φ ψ
  have hψp : ψ ∈ {φ : Module.Dual ℝ E | ∀ i, |φ (v i)| ≤ 1} := h.polar_eq hQ ▸ hψR.1
  have h1 := (abs_le.1 (hψp i)).2
  rw [evalMap_sub_apply_eq hφ']
  linarith

/-- Part (b): `ev_v (ψ - φ)` is negative exactly at the `i` for which `v i` is a
vertex of `F` that is not a vertex of `R`, where `R^◇ = [φ, ψ]` and `ev_v φ = 1`. -/
theorem IsAntipodalReps.evalMap_sub_apply_neg_iff [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hvF : ∀ i, v i ∈ (F : Set E)) (hφ' : CubeSection.evalMap v φ = 1)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ)
    (i : ι) :
    CubeSection.evalMap v (ψ - φ) i < 0 ↔
      v i ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E) := by
  have hφ := (h.evalMap_eq_one_iff hQ hc hfull hF hvF).1 hφ'
  have hviQ : v i ∈ extremePoints ℝ Q := by
    rw [h.extremePoints_eq]
    exact Or.inl ⟨i, rfl⟩
  have hextF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  have hextR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ Q :=
    R.isFaceOf.extremePoints_eq
  have hle := h.evalMap_sub_apply_nonpos hQ hφ' hψ i
  have hone := CentralAt.apply_eq_one_iff_of_polarFace_eq_segment hQ hc hfull hF hR hRF hφ hψ
    (hvF i)
  rw [evalMap_sub_apply_eq hφ'] at hle ⊢
  rw [hextF, hextR]
  simp only [mem_sdiff, mem_inter_iff]
  constructor
  · intro hlt
    exact ⟨⟨hvF i, hviQ⟩, fun hh ↦ (by linarith : ψ (v i) ≠ 1) (hone.2 hh.1)⟩
  · rintro ⟨-, hn⟩
    have hne : ψ (v i) ≠ 1 := fun h1 ↦ hn ⟨hone.1 h1, hviQ⟩
    exact sub_neg.2 (lt_of_le_of_ne (by linarith) hne)

/-- Part (b): a facet `R` of `F` has a vertex that `F` has not, that is, the set
`D_R = V(F) ∖ V(R)` is nonempty. -/
theorem PolytopeSet.nonempty_extremePoints_diff (hQ : PolytopeSet Q) (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) :
    (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E)).Nonempty := by
  have hlt : R < F := lt_of_le_of_ne hRF fun h ↦ by subst h; omega
  obtain ⟨x, hxF, hxR⟩ := Set.exists_of_ssubset (Face.extremePoints_ssubset_of_lt hQ hlt)
  exact ⟨x, hxF, hxR⟩

/-- Part (c): `[φ, ψ]` is an edge of `Q°` iff it is `R^◇` for a facet `R` of `F`. -/
theorem CentralAt.isEdge_polar_iff [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hφ : polarFace Q (F : Set E) = {φ}) :
    IsEdge (polar Q) φ ψ ↔ ∃ R : Face Q, R.rank + 1 = finrank ℝ E ∧ R ≤ F ∧
      polarFace Q (R : Set E) = segment ℝ φ ψ := by
  have h0 := hc.core_zero hQ hfull
  constructor
  · rintro ⟨H, hH2, hHseg⟩
    obtain ⟨R, hRH, hrank⟩ := exists_polarFace_eq_coe hQ hc hfull H
    have hpf : polarFace Q (R : Set E) = segment ℝ φ ψ := hRH.trans hHseg
    refine ⟨R, by omega, le_of_polarFace_subset hQ h0 ?_, hpf⟩
    rw [hφ, hpf]
    exact singleton_subset_iff.2 (left_mem_segment ℝ φ ψ)
  · rintro ⟨R, hR, -, hseg⟩
    exact ⟨OrderDual.ofDual (polarFaceEquiv hQ h0 R),
      rank_polarFace_eq hQ hc hfull (by omega), hseg⟩

/-- Part (c): the vertex `φ` of `Q°` has as many neighbours in `Q°` as `F` has
facets. -/
theorem CentralAt.natCard_isEdge_polar [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hφ : polarFace Q (F : Set E) = {φ}) :
    Nat.card {ψ : Module.Dual ℝ E // IsEdge (polar Q) φ ψ} =
      Nat.card {R : Face Q // R ≤ F ∧ R.rank + 1 = finrank ℝ E} := by
  have h0 := hc.core_zero hQ hfull
  have hex : ∀ R : {R : Face Q // R ≤ F ∧ R.rank + 1 = finrank ℝ E},
      ∃ ψ : Module.Dual ℝ E, polarFace Q (R.1 : Set E) = segment ℝ φ ψ := fun R ↦
    CentralAt.exists_polarFace_eq_segment hQ hc hfull hF R.2.2 R.2.1 hφ
  choose f hf using hex
  have hfE : ∀ R, IsEdge (polar Q) φ (f R) := fun R ↦
    (CentralAt.isEdge_polar_iff hQ hc hfull hφ).2 ⟨R.1, R.2.2, R.2.1, hf R⟩
  refine (Nat.card_eq_of_bijective (fun R ↦ (⟨f R, hfE R⟩ : {ψ // IsEdge (polar Q) φ ψ}))
    ⟨fun R R' hRR' ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩).symm
  · have hff : f R = f R' := congrArg Subtype.val hRR'
    refine Subtype.ext (eq_of_polarFace_eq hQ h0 ?_)
    rw [hf R, hf R', hff]
  · obtain ⟨R, hR, hRF, hseg⟩ := (CentralAt.isEdge_polar_iff hQ hc hfull hφ).1 hψ
    refine ⟨⟨R, hRF, hR⟩, Subtype.ext ?_⟩
    refine eq_of_segment_eq ((hf ⟨R, hRF, hR⟩).symm.trans hseg) ?_
    exact (CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment hQ hc hfull hR
      (hf ⟨R, hRF, hR⟩)).2

/-! ### Disjoint ridge complements -/

/-- If `R^◇ = [φ, ψ]` and `ev_v φ = 1`, then `ψ - φ` vanishes at every representative in `R`. -/
private theorem sub_apply_eq_zero_of_mem (hφ' : CubeSection.evalMap v φ = 1)
    (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ) {i : ι} (hi : v i ∈ (R : Set E)) :
    (ψ - φ) (v i) = 0 := by
  have hψR : ψ ∈ polarFace Q (R : Set E) := by rw [hψ]; exact right_mem_segment ℝ φ ψ
  have h1 : φ (v i) = 1 := by rw [← CubeSection.evalMap_apply, hφ']; rfl
  rw [LinearMap.sub_apply, hψR.2 _ hi, h1, sub_self]

/-- The cube interval theorem, Step 1: for a ridge `R` with `R^◇ = [φ, ψ]`, the line through the
edge
`R^◇` of `Q°` meets `Q°` exactly in that edge. -/
theorem CentralAt.add_smul_sub_mem_polar_iff [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hR : R.rank + 1 = finrank ℝ E)
    (hψ : polarFace Q (R : Set E) = segment ℝ φ ψ) (s : ℝ) :
    φ + s • (ψ - φ) ∈ polar Q ↔ s ∈ Set.Icc 0 1 := by
  obtain ⟨hψe, hne⟩ := CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment hQ hc hfull hR hψ
  have hext := extremePoints_polarFace_eq (R := R)
  rw [hψ, extremePoints_segment] at hext
  have hφe : φ ∈ extremePoints ℝ (polar Q) :=
    (show φ ∈ segment ℝ φ ψ ∩ extremePoints ℝ (polar Q) from hext ▸ Or.inl rfl).2
  refine ⟨fun hχ ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · -- `φ` would lie in the open segment between `ψ` and the point at parameter `s < 0`
      have hmem : φ ∈ openSegment ℝ ψ (φ + s • (ψ - φ)) := by
        rw [openSegment_eq_image']
        refine ⟨1 / (1 - s), ⟨by apply div_pos <;> linarith, by rw [div_lt_one] <;> linarith⟩, ?_⟩
        have h1 : 1 / (1 - s) * (s - 1) = -1 := by
          rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by linarith : (0 : ℝ) < 1 - s).ne']
          ring
        dsimp only
        rw [show φ + s • (ψ - φ) - ψ = (s - 1) • (ψ - φ) by module, smul_smul, h1]
        module
      exact hne ((mem_extremePoints.1 hφe).2 ψ hψe.1 _ hχ hmem).1
    · -- `ψ` would lie in the open segment between `φ` and the point at parameter `s > 1`
      have hmem : ψ ∈ openSegment ℝ φ (φ + s • (ψ - φ)) := by
        rw [openSegment_eq_image']
        refine ⟨1 / s, ⟨by apply div_pos <;> linarith, by rw [div_lt_one] <;> linarith⟩, ?_⟩
        dsimp only
        rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel (by linarith), one_smul,
          add_sub_cancel]
      exact hne ((mem_extremePoints.1 hψe).2 φ hφe.1 _ hχ hmem).1.symm
  · have hseg : φ + s • (ψ - φ) ∈ segment ℝ φ ψ := by rw [segment_eq_image']; exact ⟨s, hs, rfl⟩
    rw [← hψ] at hseg
    exact hseg.1

end PolarEdges

section CubeInterval

variable {κ : Type*} [Fintype κ] {R : κ → Face Q} {ψ : κ → Module.Dual ℝ E}

/-- A representative `v i` lies outside a face `G` iff it is in `V(F) ∖ V(G)`. -/
private theorem notMem_iff_mem_diff (h : IsAntipodalReps Q v) (hvF : ∀ i, v i ∈ (F : Set E))
    (G : Face Q) (i : ι) :
    v i ∉ (G : Set E) ↔ v i ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (G : Set E) := by
  have hviQ : v i ∈ extremePoints ℝ Q := by rw [h.extremePoints_eq]; exact Or.inl ⟨i, rfl⟩
  have hextF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  have hextG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ Q :=
    G.isFaceOf.extremePoints_eq
  rw [hextF, hextG]
  simp [hvF i, hviQ]

omit [Fintype κ] in
/-- If the sets `D_j = V(F) ∖ V(R j)` are pairwise disjoint, a representative outside `R j` lies in
every other `R j'`. -/
private theorem mem_of_notMem (h : IsAntipodalReps Q v) (hvF : ∀ i, v i ∈ (F : Set E))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    {i : ι} {j j' : κ} (hij : v i ∉ (R j : Set E)) (hj : j' ≠ j) : v i ∈ (R j' : Set E) := by
  by_contra hij'
  exact Set.disjoint_left.1 (hD hj) ((notMem_iff_mem_diff h hvF _ i).1 hij')
    ((notMem_iff_mem_diff h hvF _ i).1 hij)

/-- The cube interval theorem, Step 1: at a representative outside `R j`, the coordinate of
`A(t) = φ + ∑ t j' (ψ j' - φ)` depends only on `t j`. -/
theorem IsAntipodalReps.add_sum_apply_of_notMem (h : IsAntipodalReps Q v)
    (hvF : ∀ i, v i ∈ (F : Set E)) (hφ' : CubeSection.evalMap v φ = 1)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (t : κ → ℝ) {i : ι} {j : κ} (hij : v i ∉ (R j : Set E)) :
    (φ + ∑ j', t j' • (ψ j' - φ)) (v i) = (φ + t j • (ψ j - φ)) (v i) := by
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
    rw [sub_apply_eq_zero_of_mem hφ' (hψ j') (mem_of_notMem h hvF hD hij hj'), smul_zero])
    (by simp)]

/-- The cube interval theorem, Step 1: at a representative in every `R j`, `A(t)` takes the value
`1`. -/
theorem IsAntipodalReps.add_sum_apply_of_forall_mem (hφ' : CubeSection.evalMap v φ = 1)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j)) (t : κ → ℝ) {i : ι}
    (hi : ∀ j, v i ∈ (R j : Set E)) : (φ + ∑ j, t j • (ψ j - φ)) (v i) = 1 := by
  rw [LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun j _ ↦ by
    rw [LinearMap.smul_apply, sub_apply_eq_zero_of_mem hφ' (hψ j) (hi j), smul_zero], add_zero,
    ← CubeSection.evalMap_apply, hφ']
  rfl

/-- `ev_v χ` lies in the cube `[-1, 1]^ι` iff `|χ (v i)| ≤ 1` for every `i`. -/
private theorem evalMap_mem_Icc_iff (χ : Module.Dual ℝ E) :
    CubeSection.evalMap v χ ∈ Set.Icc (-1) 1 ↔ ∀ i, |χ (v i)| ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def, abs_le, CubeSection.evalMap_apply, Pi.neg_apply,
    Pi.one_apply, forall_and]

omit [Fintype κ] in
/-- The cube interval theorem, Step 1, in the cube section: `1 + s δ_j ∈ [-1, 1]^ι` iff `s ∈ [0,
1]`. -/
theorem IsAntipodalReps.one_add_smul_mem_Icc_iff [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hφ' : CubeSection.evalMap v φ = 1) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j)) (j : κ) (s : ℝ) :
    1 + s • CubeSection.evalMap v (ψ j - φ) ∈ Set.Icc (-1) 1 ↔ s ∈ Set.Icc 0 1 := by
  have hA : 1 + s • CubeSection.evalMap v (ψ j - φ) =
      CubeSection.evalMap v (φ + s • (ψ j - φ)) := by
    rw [map_add, map_smul, hφ']
  rw [← CentralAt.add_smul_sub_mem_polar_iff hQ hc hfull (hR j) (hψ j), h.polar_eq hQ, hA,
    evalMap_mem_Icc_iff]
  rfl

/-- The cube interval theorem, Step 1: `A(t) ∈ Q°` iff `t ∈ [0, 1]^κ`. -/
theorem IsAntipodalReps.add_sum_mem_polar_iff [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hvF : ∀ i, v i ∈ (F : Set E))
    (hφ' : CubeSection.evalMap v φ = 1) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (t : κ → ℝ) : φ + ∑ j, t j • (ψ j - φ) ∈ polar Q ↔ t ∈ Set.Icc 0 1 := by
  have key : ∀ j, t j ∈ Set.Icc 0 1 ↔ ∀ i, |(φ + t j • (ψ j - φ)) (v i)| ≤ 1 := fun j ↦ by
    rw [← CentralAt.add_smul_sub_mem_polar_iff hQ hc hfull (hR j) (hψ j), h.polar_eq hQ]
    rfl
  have hone : ∀ j i, v i ∈ (R j : Set E) → |(φ + t j • (ψ j - φ)) (v i)| ≤ 1 := fun j i hi ↦ by
    rw [LinearMap.add_apply, LinearMap.smul_apply, sub_apply_eq_zero_of_mem hφ' (hψ j) hi,
      smul_zero, add_zero, ← CubeSection.evalMap_apply, hφ']
    simp
  have hIcc : t ∈ Set.Icc 0 1 ↔ ∀ j, t j ∈ Set.Icc 0 1 := by
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]
  rw [h.polar_eq hQ, Set.mem_ofPred_eq, hIcc]
  refine ⟨fun hA j ↦ (key j).2 fun i ↦ ?_, fun ht i ↦ ?_⟩
  · by_cases hi : v i ∈ (R j : Set E)
    · exact hone j i hi
    · rw [← h.add_sum_apply_of_notMem hvF hφ' hψ hD t hi]
      exact hA i
  · by_cases hi : ∃ j, v i ∉ (R j : Set E)
    · obtain ⟨j, hj⟩ := hi
      rw [h.add_sum_apply_of_notMem hvF hφ' hψ hD t hj]
      exact (key j).1 (ht j) i
    · simp only [not_exists, not_not] at hi
      rw [IsAntipodalReps.add_sum_apply_of_forall_mem hφ' hψ t hi, abs_one]

omit [Fintype κ] in
/-- Part (a): the directions `δ_j = ev_v (ψ j - φ)` are linearly independent. -/
theorem IsAntipodalReps.linearIndependent_evalMap_sub [Finite κ] [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hF : F.rank = finrank ℝ E) (hvF : ∀ i, v i ∈ (F : Set E))
    (hφ' : CubeSection.evalMap v φ = 1) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E))) :
    LinearIndependent ℝ fun j ↦ CubeSection.evalMap v (ψ j - φ) := by
  let := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨x, hx⟩ := PolytopeSet.nonempty_extremePoints_diff hQ hF (hR j) (hRF j)
  obtain ⟨l, rfl⟩ : x ∈ Set.range v := h.extremePoints_eq_range_of_forall_mem hc hfull hF hvF ▸ hx.1
  have hneg := (h.evalMap_sub_apply_neg_iff hQ hc hfull hF hvF hφ' (hR j) (hRF j) (hψ j) l).2 hx
  have hl := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
    rw [CubeSection.evalMap_apply, sub_apply_eq_zero_of_mem hφ' (hψ j')
      (mem_of_notMem h hvF hD ((notMem_iff_mem_diff h hvF _ l).2 hx) hj'), mul_zero])
    (by simp)] at hl
  exact (mul_eq_zero.1 hl).resolve_right hneg.ne

omit [Fintype κ] in
/-- Part (a): the directions `ψ j - φ` of the polar edges are linearly
independent. -/
theorem IsAntipodalReps.linearIndependent_sub [Finite κ] [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : F.rank = finrank ℝ E)
    (hvF : ∀ i, v i ∈ (F : Set E)) (hφ' : CubeSection.evalMap v φ = 1)
    (hR : ∀ j, (R j).rank + 1 = finrank ℝ E) (hRF : ∀ j, R j ≤ F)
    (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E))) :
    LinearIndependent ℝ fun j ↦ ψ j - φ := by
  let := Fintype.ofFinite κ
  exact LinearIndependent.of_comp (CubeSection.evalMap v)
      (h.linearIndependent_evalMap_sub hQ hc hfull hF hvF hφ' hR hRF hψ hD)

/-- Part (c), first claim, with Steps 2 and 3: for `E₀ = ⋂ j, R j` of rank
`d - |κ|`, the polar face `E₀^◇` is the image `A([0, 1]^κ)` of the unit cube under
`A(t) = φ + ∑ t j (ψ j - φ)`. -/
theorem IsAntipodalReps.polarFace_eq_image_Icc [FiniteDimensional ℝ E] [Nonempty κ] {E₀ : Face Q}
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hF : F.rank = finrank ℝ E) (hvF : ∀ i, v i ∈ (F : Set E))
    (hφ' : CubeSection.evalMap v φ = 1) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (hE₀ : (E₀ : Set E) = ⋂ j, (R j : Set E)) (hrank : E₀.rank + Fintype.card κ = finrank ℝ E) :
    polarFace Q (E₀ : Set E) = (fun t : κ → ℝ ↦ φ + ∑ j, t j • (ψ j - φ)) '' Set.Icc 0 1 := by
  have h0 := hc.core_zero hQ hfull
  have hE₀R : ∀ j, (E₀ : Set E) ⊆ R j := fun j ↦ hE₀ ▸ Set.iInter_subset _ j
  have hseg : ∀ j, segment ℝ φ (ψ j) ⊆ polarFace Q (E₀ : Set E) := fun j ↦
    hψ j ▸ polarFace_anti Q (hE₀R j)
  have hφE : φ ∈ polarFace Q (E₀ : Set E) :=
    hseg (Classical.arbitrary κ) (left_mem_segment ℝ φ _)
  refine Subset.antisymm (fun χ hχ ↦ ?_) ?_
  · -- Step 3: `aff E₀^◇ = φ + span {ψ j - φ}` by the rank count
    have hli := h.linearIndependent_sub hQ hc hfull hF hvF hφ' hR hRF hψ hD
    have hrk : (OrderDual.ofDual (polarFaceEquiv hQ h0 E₀)).rank =
        finrank ℝ (vectorSpan ℝ (polarFace Q (E₀ : Set E))) + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one _ ⟨φ, hφE⟩
    have hW : Submodule.span ℝ (Set.range fun j ↦ ψ j - φ) =
        vectorSpan ℝ (polarFace Q (E₀ : Set E)) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact vsub_mem_vectorSpan ℝ (hseg j (right_mem_segment ℝ φ _)) hφE
      · have := rank_add_rank_polarFaceEquiv hQ h0 E₀
        rw [finrank_span_eq_card hli]
        omega
    have hχW : χ - φ ∈ Submodule.span ℝ (Set.range fun j ↦ ψ j - φ) :=
      hW ▸ vsub_mem_vectorSpan ℝ hχ hφE
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hχW
    have hχt : φ + ∑ j, t j • (ψ j - φ) = χ := by rw [ht, add_sub_cancel]
    exact ⟨t, (h.add_sum_mem_polar_iff hQ hc hfull hvF hφ' hR hψ hD t).1 (hχt ▸ hχ.1), hχt⟩
  · -- Step 2: `A(t) = 1` at the vertices of `E₀`, which are representatives in every `R j`
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(h.add_sum_mem_polar_iff hQ hc hfull hvF hφ' hR hψ hD t).2 ht, fun x hx ↦ ?_⟩
    have hext : extremePoints ℝ (E₀ : Set E) ⊆ {x | (φ + ∑ j, t j • (ψ j - φ)) x = 1} := by
      intro y hy
      have hextE : extremePoints ℝ (E₀ : Set E) = (E₀ : Set E) ∩ extremePoints ℝ Q :=
        E₀.isFaceOf.extremePoints_eq
      have hextF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
        F.isFaceOf.extremePoints_eq
      rw [hextE] at hy
      have hyF : y ∈ extremePoints ℝ (F : Set E) :=
        hextF ▸ ⟨hRF (Classical.arbitrary κ) (hE₀R _ hy.1), hy.2⟩
      rw [h.extremePoints_eq_range_of_forall_mem hc hfull hF hvF] at hyF
      obtain ⟨i, rfl⟩ := hyF
      exact IsAntipodalReps.add_sum_apply_of_forall_mem hφ' hψ t fun j ↦ hE₀R j hy.1
    have hpoly : PolytopeSet (E₀ : Set E) := E₀.isFaceOf.polytopeSet hQ
    rw [← hpoly.convexHull_extremePoints] at hx
    exact convexHull_min hext (convex_hyperplane (LinearMap.isLinear _) 1) hx

/-- Part (b): `ev_v (E₀^◇) = {1 + ∑ t j δ_j | t ∈ [0, 1]^κ}`. -/
theorem IsAntipodalReps.image_evalMap_polarFace [FiniteDimensional ℝ E] [Nonempty κ]
    {E₀ : Face Q} (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) (hF : F.rank = finrank ℝ E) (hvF : ∀ i, v i ∈ (F : Set E))
    (hφ' : CubeSection.evalMap v φ = 1) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (hE₀ : (E₀ : Set E) = ⋂ j, (R j : Set E)) (hrank : E₀.rank + Fintype.card κ = finrank ℝ E) :
    CubeSection.evalMap v '' polarFace Q (E₀ : Set E) =
      (fun t : κ → ℝ ↦ 1 + ∑ j, t j • CubeSection.evalMap v (ψ j - φ)) '' Set.Icc 0 1 := by
  rw [h.polarFace_eq_image_Icc hQ hc hfull hF hvF hφ' hR hRF hψ hD hE₀ hrank, Set.image_image]
  simp only [map_add, map_sum, map_smul, hφ']

/-- A full-dimensional set with a full facet is not `{0}`. -/
private theorem ne_singleton_zero_of_isFullFacet [FiniteDimensional ℝ E] (hfull : FullDim Q)
    (hF : IsFullFacet F) : Q ≠ {0} := by
  rintro rfl
  refine coe_ne_of_rank_eq hfull hF.1 (Subset.antisymm F.isFaceOf.isExtreme.subset ?_)
  rw [singleton_subset_iff]
  rcases hF.2 (by rw [extremePoints_singleton]; exact mem_singleton 0) with h0 | h0
  · exact h0
  · simpa using h0

omit [Fintype κ] in
/-- Part (a), representation-free: the directions `ψ j - φ_F` of the polar edges at
`φ_F` are linearly independent. -/
theorem CentralAt.linearIndependent_sub [Finite κ] [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : IsFullFacet F)
    (hφ : polarFace Q (F : Set E) = {φ}) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E))) :
    LinearIndependent ℝ fun j ↦ ψ j - φ := by
  let := Fintype.ofFinite κ
  obtain ⟨S, -, hS⟩ := hc.exists_isAntipodalReps hQ (ne_singleton_zero_of_isFullFacet hfull hF)
  obtain ⟨w, hw, hwF, -⟩ := hS.exists_forall_mem_of_isFullFacet hF
  have hφ' := (hw.evalMap_eq_one_iff hQ hc hfull hF.1 hwF).2 hφ
  exact hw.linearIndependent_sub hQ hc hfull hF.1 hwF hφ' hR hRF hψ hD

/-- Part (c), first claim, representation-free: for `E₀ = ⋂ j, R j` of rank
`d - |κ|`, `E₀^◇ = A([0, 1]^κ)` with `A(t) = φ_F + ∑ t j (ψ j - φ_F)`. -/
theorem CentralAt.polarFace_eq_image_Icc [FiniteDimensional ℝ E] [Nonempty κ] {E₀ : Face Q}
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) (hF : IsFullFacet F)
    (hφ : polarFace Q (F : Set E) = {φ}) (hR : ∀ j, (R j).rank + 1 = finrank ℝ E)
    (hRF : ∀ j, R j ≤ F) (hψ : ∀ j, polarFace Q (R j : Set E) = segment ℝ φ (ψ j))
    (hD : Pairwise fun j j' ↦ Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R j' : Set E)))
    (hE₀ : (E₀ : Set E) = ⋂ j, (R j : Set E)) (hrank : E₀.rank + Fintype.card κ = finrank ℝ E) :
    polarFace Q (E₀ : Set E) = (fun t : κ → ℝ ↦ φ + ∑ j, t j • (ψ j - φ)) '' Set.Icc 0 1 := by
  obtain ⟨S, -, hS⟩ := hc.exists_isAntipodalReps hQ (ne_singleton_zero_of_isFullFacet hfull hF)
  obtain ⟨w, hw, hwF, -⟩ := hS.exists_forall_mem_of_isFullFacet hF
  have hφ' := (hw.evalMap_eq_one_iff hQ hc hfull hF.1 hwF).2 hφ
  exact hw.polarFace_eq_image_Icc hQ hc hfull hF.1 hwF hφ' hR hRF hψ hD hE₀ hrank

end CubeInterval

end KalaiD5
