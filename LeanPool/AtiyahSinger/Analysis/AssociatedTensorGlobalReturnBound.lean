/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorSupportedReturnBound
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Comparison

/-!
# Global L² return from a supported whole-fiber family

Public module ID: M0150.

A section supported where the given base cutoff equals one is reconstructed
from its whole-fiber family. The supplied native isomorphism and metric pairing
transfer the atlas H⁰ return estimate to the global L² inclusion.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))

local notation "D" => AssociatedEquivariantFiber (E := F.Fiber) S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- A norm controlled by the original measured coordinate family on the given support. -/
def HasSupportedCoordinateNormBound {Section Coordinates : Type*}
    (supported : Section → Prop) (coordinate : Section → Coordinates → Prop)
    (regular : Coordinates → Prop) (measurable : Coordinates → Prop)
    (coordinateNorm : (u : Coordinates) → measurable u → ℝ) (sectionNorm : Section → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w, supported w →
    ∃ u, coordinate w u ∧ regular u ∧
      ∃ hu : measurable u, sectionNorm w ≤ C * coordinateNorm u hu

private theorem HasSupportedCoordinateNormBound.scale
    {Section Coordinates : Type*} {supported : Section → Prop}
    {coordinate : Section → Coordinates → Prop} {regular measurable : Coordinates → Prop}
    {coordinateNorm : (u : Coordinates) → measurable u → ℝ} {original result : Section → ℝ}
    (data : HasSupportedCoordinateNormBound
      supported coordinate regular measurable coordinateNorm original)
    (C : ℝ) (hC : 0 ≤ C) (comparison : ∀ w, result w ≤ C * original w) :
    HasSupportedCoordinateNormBound supported coordinate regular measurable
      coordinateNorm result := by
  obtain ⟨B, hB, estimate⟩ := data
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro w hw
  obtain ⟨u, hu, hr, hm, hnorm⟩ := estimate w hw
  exact ⟨u, hu, hr, hm, (comparison w).trans
    ((mul_le_mul_of_nonneg_left hnorm hC).trans_eq (mul_assoc C B _).symm)⟩

-- Normalize the original whole-fiber norms and the same global metric section.
/-- A bound on the native metric norm using the original whole-fiber coordinates. -/
def HasAssociatedSphereTensorGlobalReturnBound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    ∀ (_G₀ : AtlasBundlePresentation AT) (l : ContinuousHermitianMetric T)
      (_hl : AT.IsSmoothHermitianMetric l) (N : SmoothFiniteComplexBundle (n := n + r) Z)
      (kGlobal : SmoothHermitianMetric (n := n + r) (r := N.rank) N.Fiber)
      (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η],
      letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
      ∀ (e : Iso T N.Fiber)
        (he : IsSmoothAtlasBundleMap AT (nativeSmoothComplexBundleAtlas N.Fiber)
          e.toHom.linearMap)
        (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) AT
          e.symm.toHom.linearMap),
        (∀ (z : Z) (v w : T z), kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
          (l.toCore z).inner v w) →
        let sectionEquiv :=
          (atlasSmoothSectionEquiv AT (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
            (nativeSmoothSectionLinearEquiv N.Fiber)
        let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
        HasSupportedCoordinateNormBound
          (fun w : AT.smoothSections ↦
            ∀ z, w.val z ≠ 0 → πS z ∈ c.symm '' {x | input.cutoff x = 1})
          (fun w (u : Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber) ↦
            ∀ (z : Xp) (i : Fin a), u z i = nativeSmoothSectionLinearEquiv F.Fiber
              ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
                associatedSphereTensorLocalFiberCoordinates S E A b input.frame
                  input.frame_mem_atlas i
                  (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
                  (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z))))
          (fun u ↦ ∀ (s : ℝ) (i : Fin a),
            MemLp (fun z ↦ L.smoothToSobolev s (u z i)) 2 (volume : Measure Xp))
          (fun u ↦ ∀ i : Fin a, MemLp (fun z ↦ k.smoothToL2 ν (u z i)) 2 (volume : Measure Xp))
          (fun u hu ↦ ∑ i : Fin a, ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖)
          (fun w ↦ ‖inclusion w‖)

/-- Original whole-fiber norms bound the actual global L² section on its given base support. -/
theorem exists_associatedSphereTensorLocalizedFiber_global_return_bound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] :
    HasAssociatedSphereTensorGlobalReturnBound S E F σ hσ b input L k ν := by
  unfold HasAssociatedSphereTensorGlobalReturnBound
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let hA := σ.isSmoothAtlas_native IG hσ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let split := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace split Z
  let := isManifold_linearModelChartedSpace split Z
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  dsimp only
  intro G₀ l hl N kGlobal η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  intro e he hi hpair
  let sectionEquiv :=
    (atlasSmoothSectionEquiv AT (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
      (nativeSmoothSectionLinearEquiv N.Fiber)
  let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
  have hlocalData := exists_associatedSphereTensorLocalizedFiber_return_bound (a := a)
    S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν G₀
  let bridges := AT.exists_sobolevZero_l2_comparison G₀ l hl N kGlobal η e he hi hpair
  let Cglobal : ℝ := bridges.choose_spec.choose
  have hCglobal := bridges.choose_spec.choose_spec.2.1
  have hglobal := bridges.choose_spec.choose_spec.2.2
  let Section := AT.smoothSections
  let Coordinates := Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber
  let supported (w : Section) : Prop :=
    ∀ z, w.val z ≠ 0 → πS z ∈ c.symm '' {x | input.cutoff x = 1}
  let coordinate (w : Section) (u : Coordinates) : Prop :=
    ∀ (z : Xp) (i : Fin a), u z i = nativeSmoothSectionLinearEquiv F.Fiber
      ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
        associatedSphereTensorLocalFiberCoordinates S E A b input.frame input.frame_mem_atlas i
          (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
          (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))
  let regular (u : Coordinates) : Prop := ∀ (s : ℝ) (i : Fin a),
    MemLp (fun z ↦ L.smoothToSobolev s (u z i)) 2 (volume : Measure Xp)
  let measured (u : Coordinates) : Prop := ∀ i : Fin a,
    MemLp (fun z ↦ k.smoothToL2 ν (u z i)) 2 (volume : Measure Xp)
  let coordinateNorm (u : Coordinates) (hu : measured u) : ℝ :=
    ∑ i : Fin a, ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖
  let sobolevNorm (w : Section) : ℝ := ‖G₀.smoothToSobolev 0 w‖
  let metricNorm (w : Section) : ℝ := ‖inclusion w‖
  have localBound : HasSupportedCoordinateNormBound
      supported coordinate regular measured coordinateNorm sobolevNorm := hlocalData
  have normComparison (w : Section) : metricNorm w ≤ Cglobal * sobolevNorm w := (hglobal w).2
  exact HasSupportedCoordinateNormBound.scale localBound Cglobal hCglobal.le normComparison

end AtiyahSinger
