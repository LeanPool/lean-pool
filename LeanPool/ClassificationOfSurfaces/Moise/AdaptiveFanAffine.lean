/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan McCorvie, Jack McCarthy
-/
module

public import LeanPool.ClassificationOfSurfaces.Moise.AdaptiveTriangulation
public import LeanPool.ClassificationOfSurfaces.Moise.LocallyFiniteFaceModel

/-!
# Affine standard-coordinate formulas for adaptive fan faces

The adaptive fan realization is assembled through faithful midpoint subdivisions.  Although its
definition is geometric, on each named fan triangle its value in the original intrinsic
barycentric coordinates is one affine function of the standard planar face coordinates.  The
relative Radó weld uses this formula after composing with the inverse-affine pieces of retained
polygonal filling certificates.
-/

@[expose] public section

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

namespace LocallyFiniteTriangleComplex

variable {S : Type*} [TopologicalSpace S] (L : LocallyFiniteTriangleComplex S)

/-- Reindex standard coordinates onto the literal three-vertex type of one locally finite
face. -/
noncomputable def faceCoordExtensionAffineLF (f : L.Face) :
    (Fin 3 → ℝ) →ᵃ[ℝ] ({v // v ∈ L.faceVertices f} → ℝ) :=
  AffineMap.pi fun v =>
    (LinearMap.proj ((L.faceVertexEquiv f).symm v)).toAffineMap

@[simp] theorem faceCoordExtensionAffineLF_apply
    (f : L.Face) (z : Fin 3 → ℝ)
    (v : {v // v ∈ L.faceVertices f}) :
    L.faceCoordExtensionAffineLF f z v =
      z ((L.faceVertexEquiv f).symm v) := by
  simp [faceCoordExtensionAffineLF]

/-- The affine inverse-coordinate formula for the standard plane chart of a locally finite
face. -/
noncomputable def facePlaneInverseAffineLF (f : L.Face) :
    Plane →ᵃ[ℝ] ({v // v ∈ L.faceVertices f} → ℝ) :=
  (L.faceCoordExtensionAffineLF f).comp
    (standardTrianglePlaneComplex.faceCoords standardTriangleMeshFace)

theorem facePlaneHomeomorph_symm_val_LF (f : L.Face)
    (p : standardTrianglePlaneComplex.support) :
    ((L.facePlaneHomeomorph f).symm p).val =
      L.facePlaneInverseAffineLF f p.val := by
  let z := (standardTrianglePlaneComplex.realizationHomeomorph
    standardTrianglePlaneComplex_pure).symm p
  have hz : z.val = standardTrianglePlaneComplex.faceCoords
      standardTriangleMeshFace p.val := by
    apply standardTrianglePlaneComplex.realizationHomeomorph_symm_val_eq_faceCoords
      standardTrianglePlaneComplex_pure standardTriangleMeshFace p
    change p.val ∈ standardTrianglePlaneComplex.cellCarrier
      (Finset.univ : Finset (Fin 3))
    rw [standardTriangle_cellCarrier_univ]
    exact p.property
  change
    (L.faceReindexFromStandard f
      (standardRealizationToSimplex z)).val =
        L.facePlaneInverseAffineLF f p.val
  funext v
  simp only [faceReindexFromStandard, standardRealizationToSimplex,
    facePlaneInverseAffineLF, AffineMap.comp_apply,
    L.faceCoordExtensionAffineLF_apply]
  exact congrFun hz ((L.faceVertexEquiv f).symm v)

end LocallyFiniteTriangleComplex

namespace IntrinsicTwoComplex

variable {K : IntrinsicTwoComplex} {U : Set K.realization}
variable [K.AdaptiveSafety U]
variable [AdaptiveSafety.IsAdmissible (K := K) (U := U)]

/-- Relabeling a global adaptive fan simplex preserves the source-weighted affine sum. -/
theorem adaptiveFanRelabel_source_sum_apply
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (x : stdSimplex ℝ
      {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f})
    (v : (K.safeSubdivision f.1.1).refined.Vertex) :
    (∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
        (K.adaptiveFanRelabelSimplex U hU f x) p *
          (K.adaptiveFanVertexSource U hU f p).val v) =
      ∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
        x ((K.adaptiveFanFaceVertexEquiv U hU f).symm p) *
          (K.adaptiveFanVertexSource U hU f p).val v := by
  classical
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  let q : {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f} :=
    (K.adaptiveFanFaceVertexEquiv U hU f).symm p
  have hweight :=
    K.adaptiveFanRelabel_extended_apply U hU f x q.val
  change
    extendFaceCoordinates (K.adaptiveFanFaceVertices U hU f)
        (K.adaptiveFanRelabelSimplex U hU f x) p.val =
      extendFaceCoordinates (K.adaptiveGlobalFanFaceVertices U hU f) x q.val
    at hweight
  rw [extendFaceCoordinates_of_mem _ _ p.property,
    extendFaceCoordinates_of_mem _ _ q.property] at hweight
  exact hweight

theorem adaptiveGlobalFanFaceMap_standardAffine_point
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (aQ : ((K.safeSubdivision f.1.1).refined.Vertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ))
    (haQ : ∀ z : (K.safeSubdivision f.1.1).refined.realization,
      z ∈ (K.safeSubdivision f.1.1).refined.faceCarrier f.1.2.val.val →
        ((K.safeSubdivision f.1.1).homeo z).val = aQ z.val)
    (b : ({v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f} → ℝ) →ₗ[ℝ]
      (K.safeSubdivision f.1.1).refined.Vertex → ℝ)
    (hb : ∀ (z : {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f} → ℝ)
      (v : (K.safeSubdivision f.1.1).refined.Vertex),
      b z v = ∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
        z ((K.adaptiveFanFaceVertexEquiv U hU f).symm p) *
          (K.adaptiveFanVertexSource U hU f p).val v) :
    ∀ x : stdSimplex ℝ
      {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f},
      ((K.safeSubdivision f.1.1).homeo
          (K.adaptiveFanSourcePoint U hU f
            (K.adaptiveFanRelabelSimplex U hU f x))).val =
        aQ (b ((K.adaptiveLocallyFiniteTriangleComplex U hU).facePlaneInverseAffineLF f
          ((K.adaptiveLocallyFiniteTriangleComplex U hU).facePlaneHomeomorph f x).val)) := by
  classical
  let R := K.adaptiveLocallyFiniteTriangleComplex U hU
  let Q := K.safeSubdivision f.1.1
  intro x
  let y := K.adaptiveFanRelabelSimplex U hU f x
  have hyCarrier : K.adaptiveFanSourcePoint U hU f y ∈
      Q.refined.faceCarrier f.1.2.val.val :=
    K.adaptiveFanSourcePoint_mem_carrier U hU f y
  have hxPlane : x.val = R.facePlaneInverseAffineLF f
      (R.facePlaneHomeomorph f x).val := by
    have h := R.facePlaneHomeomorph_symm_val_LF f (R.facePlaneHomeomorph f x)
    rw [(R.facePlaneHomeomorph f).symm_apply_apply] at h
    exact h
  change (Q.homeo (K.adaptiveFanSourcePoint U hU f y)).val =
    aQ (b (R.facePlaneInverseAffineLF f (R.facePlaneHomeomorph f x).val))
  rw [haQ _ hyCarrier]
  apply congrArg aQ
  rw [← hxPlane, K.adaptiveFanSourcePoint_val]
  funext v
  rw [hb]
  exact K.adaptiveFanRelabel_source_sum_apply hU f x v

/-- The affine subdivision map on the refined face supporting a global fan. -/
noncomputable def adaptiveGlobalFanAffinePiece
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :
    ((K.safeSubdivision f.1.1).refined.Vertex → ℝ) →ᵃ[ℝ] (K.Vertex → ℝ) :=
  Classical.choose ((K.safeSubdivision f.1.1).affineOnFace
    f.1.2.val.val f.1.2.val.property)

/-- The linear map that relabels global fan coordinates into refined coordinates. -/
noncomputable def adaptiveGlobalFanLinearPiece
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :
    ({v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f} → ℝ) →ₗ[ℝ]
      ((K.safeSubdivision f.1.1).refined.Vertex → ℝ) :=
  ∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
    (LinearMap.proj
      ((K.adaptiveFanFaceVertexEquiv U hU f).symm p)).smulRight
        (K.adaptiveFanVertexSource U hU f p).val

/-- The affine map describing one global adaptive fan face in standard coordinates. -/
noncomputable def adaptiveGlobalFanMapStandardAffine
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :
    Plane →ᵃ[ℝ] (K.Vertex → ℝ) :=
  ((K.adaptiveGlobalFanAffinePiece hU f).comp
      (K.adaptiveGlobalFanLinearPiece hU f).toAffineMap).comp
    ((K.adaptiveLocallyFiniteTriangleComplex U hU).facePlaneInverseAffineLF f)

/-- The standard simplex indexing a global adaptive fan face. -/
noncomputable abbrev adaptiveGlobalFanSimplex (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :=
  stdSimplex ℝ {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f}

/-- The intrinsic-coordinate value of a global adaptive fan face map. -/
noncomputable def adaptiveGlobalFanFaceMapValue
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :
    K.adaptiveGlobalFanSimplex hU f → (K.Vertex → ℝ) :=
  fun x ↦ (K.adaptiveGlobalFanFaceMap U hU f x).val.val

theorem adaptiveGlobalFanMapStandardAffine_apply
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (x : stdSimplex ℝ
      {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f}) :
    K.adaptiveGlobalFanFaceMapValue hU f x =
      K.adaptiveGlobalFanMapStandardAffine hU f
        ((K.adaptiveLocallyFiniteTriangleComplex U hU).facePlaneHomeomorph f x).val := by
  classical
  have haQ := Classical.choose_spec ((K.safeSubdivision f.1.1).affineOnFace
    f.1.2.val.val f.1.2.val.property)
  have hb : ∀ (z : {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f} → ℝ)
      (v : (K.safeSubdivision f.1.1).refined.Vertex),
      K.adaptiveGlobalFanLinearPiece hU f z v =
        ∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
          z ((K.adaptiveFanFaceVertexEquiv U hU f).symm p) *
            (K.adaptiveFanVertexSource U hU f p).val v := by
    intro z v
    rw [adaptiveGlobalFanLinearPiece, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  have hpoint := K.adaptiveGlobalFanFaceMap_standardAffine_point hU f
    (K.adaptiveGlobalFanAffinePiece hU f) haQ
      (K.adaptiveGlobalFanLinearPiece hU f) hb x
  simpa only [adaptiveGlobalFanFaceMapValue, adaptiveGlobalFanFaceMap,
    adaptiveFanFaceMap, adaptiveGlobalFanMapStandardAffine, AffineMap.comp_apply,
    LinearMap.coe_toAffineMap] using hpoint

/- One adaptive global fan face is affine, in original intrinsic barycentric coordinates, as a
function of its standard planar face coordinates. -/
theorem adaptiveGlobalFanFaceMap_standardAffine
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU) :
    ∃ a : Plane →ᵃ[ℝ] (K.Vertex → ℝ),
      ∀ x : K.adaptiveGlobalFanSimplex hU f,
        K.adaptiveGlobalFanFaceMapValue hU f x =
          a ((K.adaptiveLocallyFiniteTriangleComplex U hU).facePlaneHomeomorph f x).val := by
  refine ⟨K.adaptiveGlobalFanMapStandardAffine hU f, ?_⟩
  intro x
  exact K.adaptiveGlobalFanMapStandardAffine_apply hU f x

/-- On one local fan triangle, the transported old barycentric coordinates are the
barycentric weighted sum of the coordinates of its three geometric vertices.  This is the
supporting-face formula used by the bordered chart straightening. -/
theorem adaptiveFanFaceMap_val_eq_vertex_sum
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (x : stdSimplex ℝ {p // p ∈ K.adaptiveFanFaceVertices U hU f}) :
    (K.adaptiveFanFaceMap U hU f x).val.val =
      fun v ↦ ∑ p : {p // p ∈ K.adaptiveFanFaceVertices U hU f},
        x p * p.val.val v := by
  classical
  let Q := K.safeSubdivision f.1.1
  obtain ⟨a, ha⟩ := Q.affineOnFace f.1.2.val.val f.1.2.val.property
  have hsourceCarrier : K.adaptiveFanSourcePoint U hU f x ∈
      Q.refined.faceCarrier f.1.2.val.val :=
    K.adaptiveFanSourcePoint_mem_carrier U hU f x
  have hvertex (p : {p // p ∈ K.adaptiveFanFaceVertices U hU f}) :
      a (K.adaptiveFanVertexSource U hU f p).val = p.val.val := by
    have hpCarrier := K.adaptiveFanVertexSource_mem_carrier U hU f p
    have hpAffine := ha (K.adaptiveFanVertexSource U hU f p) hpCarrier
    rw [← hpAffine]
    exact congrArg Subtype.val (Q.homeo.apply_symm_apply p.val)
  change (Q.homeo (K.adaptiveFanSourcePoint U hU f x)).val =
    fun v ↦ ∑ p, x p * p.val.val v
  rw [ha _ hsourceCarrier, K.adaptiveFanSourcePoint_val U hU f x,
    affineMap_apply_weighted_sum a
      (fun p ↦ (K.adaptiveFanVertexSource U hU f p).val) x]
  funext v
  apply Finset.sum_congr rfl
  intro p _
  rw [hvertex p]

/-- The same vertex-sum formula after relabeling a fan triangle by the global vertex type of
the locally finite adaptive complex. -/
theorem adaptiveGlobalFanFaceMap_val_eq_vertex_sum
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (x : stdSimplex ℝ
      {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f}) :
    (K.adaptiveGlobalFanFaceMap U hU f x).val.val =
      fun k ↦ ∑ v :
          {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f},
        x v * v.val.val.val k := by
  classical
  let E := K.adaptiveFanFaceVertexEquiv U hU f
  let y := K.adaptiveFanRelabelSimplex U hU f x
  rw [show K.adaptiveGlobalFanFaceMap U hU f x =
      K.adaptiveFanFaceMap U hU f y by rfl,
    K.adaptiveFanFaceMap_val_eq_vertex_sum hU f y]
  funext k
  rw [← E.sum_comp
    (fun p : {p // p ∈ K.adaptiveFanFaceVertices U hU f} ↦
      y p * p.val.val k)]
  apply Finset.sum_congr rfl
  intro v _
  have hweight :
      y (E v) = x v := by
    let gv : K.AdaptiveFanVertex U hU := v.val
    have h :=
      K.adaptiveFanRelabel_extended_apply U hU f x gv
    have hp : gv.val ∈ K.adaptiveFanFaceVertices U hU f :=
      (E v).property
    rw [extendFaceCoordinates_of_mem
        (K.adaptiveFanFaceVertices U hU f)
          (K.adaptiveFanRelabelSimplex U hU f x) hp,
      extendFaceCoordinates_of_mem
        (K.adaptiveGlobalFanFaceVertices U hU f) x v.property] at h
    have hEv :
        E v = (⟨gv.val, hp⟩ :
          {p // p ∈ K.adaptiveFanFaceVertices U hU f}) := by
      apply Subtype.ext
      rfl
    rw [hEv]
    simpa only [y] using h
  rw [hweight]
  rfl

/-- The vertices of an adaptive fan face whose geometric source points lie in an old
barycentric carrier. -/
noncomputable def adaptiveGlobalFanFaceVerticesInCarrier
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (b : Finset K.Vertex) : Finset (K.AdaptiveFanVertex U hU) := by
  classical
  exact
    (K.adaptiveGlobalFanFaceVertices U hU f).filter
      (fun w : K.AdaptiveFanVertex U hU ↦
        w.val ∈ K.faceCarrier b)

/-- Pulling an old barycentric face carrier back to one adaptive fan triangle gives the
simplex face spanned by precisely those adaptive vertices which lie in the old carrier. -/
theorem adaptiveGlobalFanFaceMap_mem_faceCarrier_iff_supported
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (b : Finset K.Vertex)
    (x : stdSimplex ℝ
      {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f}) :
    (K.adaptiveGlobalFanFaceMap U hU f x).val ∈ K.faceCarrier b ↔
      ∀ v :
          {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f},
        v.val ∉ K.adaptiveGlobalFanFaceVerticesInCarrier hU f b →
          x v = 0 := by
  classical
  rw [K.mem_faceCarrier_iff]
  rw [K.adaptiveGlobalFanFaceMap_val_eq_vertex_sum hU f x]
  constructor
  · intro hsupport v hv
    have hvNot : v.val.val ∉ K.faceCarrier b := by
      simpa only [adaptiveGlobalFanFaceVerticesInCarrier,
        Finset.mem_filter, v.property, true_and] using hv
    rw [K.mem_faceCarrier_iff] at hvNot
    push Not at hvNot
    obtain ⟨k, hkb, hvk⟩ := hvNot
    have hvkPos : 0 < v.val.val.val k :=
      lt_of_le_of_ne (v.val.val.property.1.1 k)
        (Ne.symm hvk)
    by_contra hxv
    have hxvPos : 0 < x v :=
      lt_of_le_of_ne (x.property.1 v) (Ne.symm hxv)
    have hsumPos :
        0 < ∑ w :
            {w // w ∈ K.adaptiveGlobalFanFaceVertices U hU f},
          x w * w.val.val.val k := by
      apply Finset.sum_pos'
      · intro w _
        exact mul_nonneg (x.property.1 w) (w.val.val.property.1.1 k)
      · exact ⟨v, Finset.mem_univ v, mul_pos hxvPos hvkPos⟩
    have hzero := hsupport k hkb
    exact (ne_of_gt hsumPos) hzero
  · intro hx k hkb
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv :
        v.val ∈ K.adaptiveGlobalFanFaceVerticesInCarrier hU f b
    · have hvCarrier : v.val.val ∈ K.faceCarrier b :=
        (by
          simpa only [adaptiveGlobalFanFaceVerticesInCarrier,
            Finset.mem_filter, v.property, true_and] using hv)
      have hvzero :=
        (K.mem_faceCarrier_iff b v.val.val).mp hvCarrier k hkb
      rw [hvzero, mul_zero]
    · rw [hx v hv, zero_mul]

/-- Iterating the strict-interior preservation of midpoint subdivision reaches a level-zero
parent without requiring dependent arithmetic casts in downstream arguments. -/
private theorem exists_levelZeroAncestor_relInterior
    (n : ℕ) (s : K.LevelFace n) :
    ∃ a₀ : K.LevelFace 0,
      K.levelFaceRelInterior s ⊆ K.levelFaceRelInterior a₀ := by
  induction n with
  | zero =>
      exact ⟨s, Set.Subset.rfl⟩
  | succ n ih =>
      let p : K.LevelFace n := K.levelParentFace n s
      obtain ⟨a₀, ha₀⟩ := ih p
      exact ⟨a₀,
        (K.levelFaceRelInterior_subset_parent n s).trans ha₀⟩

/-- The cone center of an adaptive fan face lies in the relative interior of its unique
level-zero parent.  Hence it misses every proper old face of cardinality at most two in any
old triangle to which the refined face is subordinate. -/
theorem adaptiveFaceCenter_not_mem_faceCarrier_of_subordinate
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (t : K.Face)
    (hsub : ∀ x : (K.safeSubdivision f.1.1).refined.realization,
      x ∈ (K.safeSubdivision f.1.1).refined.faceCarrier f.1.2.val.val →
        (K.safeSubdivision f.1.1).homeo x ∈ K.faceCarrier t.val)
    (b : Finset K.Vertex) (hbt : b ⊆ t.val) (hbcard : b.card ≤ 2) :
    K.adaptiveFaceCenter U f.1 ∉ K.faceCarrier b := by
  classical
  let s : K.LevelFace f.1.1 := f.1.2.val
  obtain ⟨a₀, ha₀⟩ :=
    exists_levelZeroAncestor_relInterior (K := K) f.1.1 s
  let t₀ : K.LevelFace 0 := by
    change K.Face
    exact t
  have hcenterAnc :
      K.adaptiveFaceCenter U f.1 ∈ K.levelFaceRelInterior a₀ := by
    apply ha₀
    exact K.adaptiveFaceCenter_mem_relInterior U f.1
  have hcenterParent :
      K.adaptiveFaceCenter U f.1 ∈ K.levelFaceCarrier t₀ := by
    have hc := K.adaptiveFaceCenter_mem_carrier U f.1
    obtain ⟨z, hz, hzeq⟩ := hc
    have hzParent := hsub z hz
    rw [hzeq] at hzParent
    change K.adaptiveFaceCenter U f.1 ∈
      (Subdivision.refl K).homeo '' K.faceCarrier t.val
    exact ⟨K.adaptiveFaceCenter U f.1, hzParent, rfl⟩
  have hat : a₀ = t₀ := by
    by_contra hne
    exact Set.disjoint_left.mp
      (K.disjoint_levelFaceRelInterior_levelFaceCarrier hne)
        hcenterAnc hcenterParent
  have hcenterRel :
      K.adaptiveFaceCenter U f.1 ∈ K.levelFaceRelInterior t₀ := by
    rw [← hat]
    exact hcenterAnc
  have hcenterPos :
      ∀ v ∈ t.val, 0 < (K.adaptiveFaceCenter U f.1).val v := by
    change K.adaptiveFaceCenter U f.1 ∈
      (K.safeSubdivision 0).homeo ''
        {x : (K.safeSubdivision 0).refined.realization |
          x ∈ (K.safeSubdivision 0).refined.faceCarrier t₀.val ∧
            ∀ v ∈ t₀.val, 0 < x.val v} at hcenterRel
    obtain ⟨z, ⟨-, hzpos⟩, hzeq⟩ := hcenterRel
    have hval :
        z.val = (K.adaptiveFaceCenter U f.1).val := by
      have := congrArg Subtype.val hzeq
      exact this
    intro v hvt
    rw [← congrFun hval v]
    exact hzpos v hvt
  have hproper : b ⊂ t.val := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hbt, ?_⟩
    intro h
    have := congrArg Finset.card h
    rw [K.faces_card t.val t.property] at this
    omega
  obtain ⟨v, hvt, hvb⟩ := Finset.exists_of_ssubset hproper
  intro hcenterB
  have hzero :=
    (K.mem_faceCarrier_iff b (K.adaptiveFaceCenter U f.1)).mp
      hcenterB v hvb
  have hpos := hcenterPos v hvt
  rw [hzero] at hpos
  exact (lt_irrefl 0 hpos)

/-- If one declared fan vertex misses an old carrier, that pullback carrier has at most two
vertices and hence is an exposed proper face of the adaptive triangle. -/
theorem adaptiveGlobalFanFaceMap_exists_exposedFace
    (hU : IsOpen U) (f : K.AdaptiveFanFace U hU)
    (b : Finset K.Vertex)
    (v₀ : {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f})
    (hv₀ : v₀.val.val ∉ K.faceCarrier b) :
    ∃ d : Finset (K.AdaptiveFanVertex U hU),
      d ⊆ K.adaptiveGlobalFanFaceVertices U hU f ∧
        d.card ≤ 2 ∧
        ∀ x : stdSimplex ℝ
            {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f},
          ((K.adaptiveGlobalFanFaceMap U hU f x).val ∈ K.faceCarrier b ↔
            ∀ v :
                {v // v ∈ K.adaptiveGlobalFanFaceVertices U hU f},
              v.val ∉ d → x v = 0) := by
  classical
  let d := K.adaptiveGlobalFanFaceVerticesInCarrier hU f b
  refine ⟨d, Finset.filter_subset _ _, ?_, ?_⟩
  · have hv₀d : v₀.val ∉ d := by
      simp only [d, adaptiveGlobalFanFaceVerticesInCarrier,
        Finset.mem_filter, v₀.property, true_and]
      exact hv₀
    have hproper :
        d ⊂ K.adaptiveGlobalFanFaceVertices U hU f := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      apply hv₀d
      rw [heq]
      exact v₀.property
    have hcard :=
      Finset.card_lt_card hproper
    have hthree :
        (K.adaptiveGlobalFanFaceVertices U hU f).card = 3 :=
      (K.adaptiveLocallyFiniteTriangleComplex U hU).faceVertices_card f
    omega
  · intro x
    exact
      K.adaptiveGlobalFanFaceMap_mem_faceCarrier_iff_supported hU f b x

end IntrinsicTwoComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
