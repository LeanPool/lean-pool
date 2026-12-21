/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalizedL2Bound
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Comparison

/-!
# The actual global metric controls compact whole-fiber localization

Public module ID: M0148.

The unchanged localized sphere families are bounded by the actual global L²
completion in the specified native model. The same original atlas, smooth
isomorphism and metric pairing determine the global inclusion. This composes
the exact original product-coordinate estimate with the original zero-order
metric comparison; all constants are selected before the global section.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- An estimate in the given atlas sections and the original pair of native L² norms. -/
def HasPairedNativeL2Estimate {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (A : SmoothComplexBundleAtlas (n := m) Source) (A' : SmoothComplexBundleAtlas (n := m) Target)
    (estimate : (A.smoothSections → ℝ) → (A'.smoothSections → ℝ) → Prop) : Prop :=
  ∀ (_G₀ : AtlasBundlePresentation A) (_G₀' : AtlasBundlePresentation A')
    (l : ContinuousHermitianMetric Source) (_hl : A.IsSmoothHermitianMetric l)
    (l' : ContinuousHermitianMetric Target) (_hl' : A'.IsSmoothHermitianMetric l')
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η],
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
    ∀ (e : Iso Source N.Fiber)
      (he : IsSmoothAtlasBundleMap A (nativeSmoothComplexBundleAtlas N.Fiber)
        e.toHom.linearMap)
      (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) A
        e.symm.toHom.linearMap)
      (e' : Iso Target N'.Fiber)
      (he' : IsSmoothAtlasBundleMap A' (nativeSmoothComplexBundleAtlas N'.Fiber)
        e'.toHom.linearMap)
      (hi' : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N'.Fiber) A'
        e'.symm.toHom.linearMap),
      (∀ (z : M) (v w : Source z),
        kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
          (l.toCore z).inner v w) →
      (∀ (z : M) (v w : Target z),
        kGlobal'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) =
          (l'.toCore z).inner v w) →
      let sectionEquiv :=
        (atlasSmoothSectionEquiv A (nativeSmoothComplexBundleAtlas N.Fiber) e he hi).trans
          (nativeSmoothSectionLinearEquiv N.Fiber)
      let sectionEquiv' :=
        (atlasSmoothSectionEquiv A' (nativeSmoothComplexBundleAtlas N'.Fiber)
          e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
      let inclusion := (kGlobal.smoothToL2 η).comp sectionEquiv.toLinearMap
      let inclusion' := (kGlobal'.smoothToL2 η).comp sectionEquiv'.toLinearMap
      estimate (fun w ↦ ‖inclusion w‖) (fun u ↦ ‖inclusion' u‖)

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

-- Normalize the same original section in local fiber and global metric L² coordinates.
/-- A common section norm controls all measured coordinate norms. -/
def HasCoordinateNormUpperBound {Section Coordinates Index : Type*}
    (coordinate : Section → Coordinates → Prop) (regular : Coordinates → Prop)
    (measured : Coordinates → Prop)
    (coordinateNorm : (u : Coordinates) → measured u → Index → ℝ) (sectionNorm : Section → ℝ) :
    Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
    ∃ u, coordinate w u ∧ regular u ∧
      ∃ hu : measured u, ∀ i, coordinateNorm u hu i ≤ C * sectionNorm w

private theorem HasCoordinateNormUpperBound.scale {Section Coordinates Index : Type*}
    {coordinate : Section → Coordinates → Prop} {regular measured : Coordinates → Prop}
    {coordinateNorm : (u : Coordinates) → measured u → Index → ℝ} {original result : Section → ℝ}
    (data : HasCoordinateNormUpperBound coordinate regular measured coordinateNorm original)
    (C : ℝ) (hC : 0 ≤ C) (comparison : ∀ w, original w ≤ C * result w) :
    HasCoordinateNormUpperBound coordinate regular measured coordinateNorm result := by
  obtain ⟨B, hB, estimate⟩ := data
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro w
  obtain ⟨u, hu, hr, hm, hnorm⟩ := estimate w
  have hbound := (mul_le_mul_of_nonneg_left (comparison w) hB).trans_eq
    (mul_assoc B C (result w)).symm
  exact ⟨u, hu, hr, hm, fun i ↦ (hnorm i).trans hbound⟩

/-- The given native L² norm controls every localized whole-fiber coordinate. -/
def HasAssociatedSphereTensorGlobalL2Bound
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
        HasCoordinateNormUpperBound
          (fun (w : AT.smoothSections)
              (u : Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber) ↦
            ∀ (z : Xp) (i : Fin a), u z i = nativeSmoothSectionLinearEquiv F.Fiber
              ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
                associatedSphereTensorLocalFiberCoordinates S E A b input.frame
                  input.frame_mem_atlas i
                  (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
                  (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z))))
          (fun u ↦ ∀ (s : ℝ) (i : Fin a),
            MemLp (fun z ↦ L.smoothToSobolev s (u z i)) 2 (volume : Measure Xp))
          (fun u ↦ ∀ i : Fin a, MemLp (fun z ↦ k.smoothToL2 ν (u z i)) 2 (volume : Measure Xp))
          (fun u hu i ↦ ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖)
          (fun w ↦ ‖inclusion w‖)

/-- Whole-fiber localization is bounded by the specified actual global metric L² norm. -/
theorem exists_associatedSphereTensorLocalizedFiber_global_l2_bound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] :
    HasAssociatedSphereTensorGlobalL2Bound S E F σ hσ b input L k ν := by
  unfold HasAssociatedSphereTensorGlobalL2Bound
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
  have hlocalData := exists_associatedSphereTensorLocalizedFiber_l2_bound (a := a)
    S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν G₀
  let bridges := AT.exists_sobolevZero_l2_comparison G₀ l hl N kGlobal η e he hi hpair
  let Cglobal : ℝ := bridges.choose
  have hCglobal := bridges.choose_spec.choose_spec.1
  have hglobal := bridges.choose_spec.choose_spec.2.2
  let Section := AT.smoothSections
  let Coordinates := Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber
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
  let coordinateNorm (u : Coordinates) (hu : measured u) (i : Fin a) : ℝ :=
    ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖
  let sobolevNorm (w : Section) : ℝ := ‖G₀.smoothToSobolev 0 w‖
  let metricNorm (w : Section) : ℝ := ‖inclusion w‖
  have localBound : HasCoordinateNormUpperBound
      coordinate regular measured coordinateNorm sobolevNorm := hlocalData
  have normComparison (w : Section) : sobolevNorm w ≤ Cglobal * metricNorm w := (hglobal w).1
  exact HasCoordinateNormUpperBound.scale localBound Cglobal hCglobal.le normComparison

end AtiyahSinger
