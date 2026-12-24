/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentSplitting

/-!
# Proper homotopy of the inverse associated cotangent realizations

Public module ID: M1071.

Two supplied smooth horizontal lifts give inverse cotangent realizations from
the actual upstairs cotangent bundle to the same pulled associated quotient.
The path below is fixed by convex interpolation of the horizontal lift and
the original cotangent splitting formulas. The common vertical comparison is
recovered from the exact representative formulas of the two realizations.

This is the geometric choice-independence needed before SG III.13 (13.16).
The compact-support K-theory transport uses these inverse maps. The existing
proper homotopy of the inverse generic splittings has the opposite direction;
an arbitrary proper homotopy cannot simply be inverted.

No compactness, separation, paracompactness, or metric choice is required once
the two smooth lifts are supplied. Properness of the entire time-dependent map
comes from an explicit homeomorphism of cylinders and compactness of time.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff unitInterval

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent verticalTangentTopology

open Set Topology in
private theorem exists_properHomotopy_of_inverseCylinder {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a₀ a₁ : Z ≃ₜ X) (e₀ e₁ : X ≃ₜ Y) (e : I × Y ≃ₜ I × X)
    (f : I × X → Y) (hf : ∀ p, (e.symm p).2 = f p)
    (h₀ : ∀ x : X, e.symm (0, x) = (0, e₀ x))
    (h₁ : ∀ x : X, e.symm (1, x) = (1, e₁ x))
    (hcommon : ∀ z : Z, e₀ (a₀ z) = e₁ (a₁ z)) :
    ∃ H : ContinuousMap.Homotopy (⟨a₀.symm, a₀.symm.continuous⟩ : C(X, Z))
        ⟨a₁.symm, a₁.symm.continuous⟩,
      (∀ p, H p = a₀.symm (e₀.symm (f p))) ∧ IsProperMap H := by
  let c := a₀.trans e₀
  have hendpoint (x : X) : c.symm (e₁ x) = a₁.symm x := by
    apply c.injective
    rw [c.apply_symm_apply]
    change e₁ x = e₀ (a₀ (a₁.symm x))
    rw [hcommon, a₁.apply_symm_apply]
  let H : ContinuousMap.Homotopy (⟨a₀.symm, a₀.symm.continuous⟩ : C(X, Z))
      ⟨a₁.symm, a₁.symm.continuous⟩ :=
    { toFun := fun p ↦ c.symm (e.symm p).2
      continuous_toFun := c.symm.continuous.comp (continuous_snd.comp e.symm.continuous)
      map_zero_left := fun x ↦ (congrArg (fun p : I × Y ↦ c.symm p.2) (h₀ x)).trans
        (congrArg a₀.symm (e₀.symm_apply_apply x))
      map_one_left := fun x ↦ (congrArg (fun p : I × Y ↦ c.symm p.2) (h₁ x)).trans (hendpoint x) }
  exact ⟨H, fun p ↦ congrArg c.symm (hf p), c.symm.isProperMap.comp
    ((isProperMap_snd_of_compactSpace («X» := I) («Y» := Y)).comp e.symm.isProperMap)⟩

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "Y" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
local notation "Q" => PrincipalBundlePullback (cotangentProjection (n := n) (M := B)) projection
local notation "C" => fun z : Z ↦ TangentSpace 𝓘(ℝ, E × R) z →L[ℝ] ℝ
local notation "q" => smoothAssociatedSphereProjection S

/-- The actual convex path, using the fixed canonical comparison recovered at the first lift. -/
def associatedSphereCotangentInverseHomotopyMap
    (H₀ H₁ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift q) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    unitInterval × TotalSpace ((E × R) →L[ℝ] ℝ) C → AssociatedBundle G Q Y := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := verticalTangentFiberBundle q (associatedSphereProjection_isSubmersion S)
  letI := verticalTangentVectorBundle q (associatedSphereProjection_isSubmersion S)
  letI := verticalTangentContMDiffVectorBundle q (associatedSphereProjection_isSubmersion S)
  intro p
  -- Interpolate only the supplied lift; the actual vertical restriction remains fixed.
  exact (associatedSphereCotangentHomeomorph S H₀).symm
    ((H₀.cotangentSplitHomeomorph q (associatedSphereProjection_isSubmersion S)).symm
      ⟨p.2.proj,
        p.2.snd.comp ((1 - (p.1 : ℝ)) • H₀.lift p.2.proj + (p.1 : ℝ) • H₁.lift p.2.proj),
        verticalCotangentRestriction q p.2.proj p.2.snd⟩)

-- Compare the entire time cylinders and then identify the original quotient endpoints.
open Function Set Topology in
/-- The specified convex path is a proper homotopy between the exact inverse realizations. -/
theorem exists_associatedSphereCotangentInverse_properHomotopy
    (H₀ H₁ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift q) :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    ∃ H : ContinuousMap.Homotopy
        (⟨(associatedSphereCotangentHomeomorph S H₀).symm,
          (associatedSphereCotangentHomeomorph S H₀).symm.continuous⟩ :
          C(TotalSpace ((E × R) →L[ℝ] ℝ) C, AssociatedBundle G Q Y))
        (⟨(associatedSphereCotangentHomeomorph S H₁).symm,
          (associatedSphereCotangentHomeomorph S H₁).symm.continuous⟩ :
          C(TotalSpace ((E × R) →L[ℝ] ℝ) C, AssociatedBundle G Q Y)),
      (∀ p, H p = associatedSphereCotangentInverseHomotopyMap S H₀ H₁ p) ∧
        IsProperMap H := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let V := VerticalTangentModel (E × R) E
  let W := VerticalCotangentFiber («E» := E × R) (F := E) (q : Z → B)
  let Bc := ((q : Z → B) *ᵖ (fun b : B ↦ TangentSpace (𝓡 n) b →L[ℝ] ℝ))
  let Ct := TotalSpace ((E × R) →L[ℝ] ℝ) C
  let Split := TotalSpace ((E →L[ℝ] ℝ) × (V →L[ℝ] ℝ)) (Bc ×ᵇ W)
  let e₀ : Ct ≃ₜ Split := H₀.cotangentSplitHomeomorph q hq
  let e₁ : Ct ≃ₜ Split := H₁.cotangentSplitHomeomorph q hq
  let cylinder := SmoothHorizontalLift.exists_cotangentSplit_cylinder q hq H₀ H₁
  let e := cylinder.choose
  -- Both lifts give the same base and vertical covectors on each principal representative.
  let a₀ := associatedSphereCotangentHomeomorph S H₀
  let a₁ := associatedSphereCotangentHomeomorph S H₁
  have hcommon (u : AssociatedBundle G Q Y) : e₀ (a₀ u) = e₁ (a₁ u) := by
    induction u using Quotient.inductionOn with
    | h z =>
      have h₀ := (exists_associatedSphereCotangentHomeomorph S H₀).choose_spec z.1 z.2
      have h₁ := (exists_associatedSphereCotangentHomeomorph S H₁).choose_spec z.1 z.2
      change e₀ (a₀ (associatedBundleMk G Q Y z.1 z.2)) =
        e₁ (a₁ (associatedBundleMk G Q Y z.1 z.2))
      change a₀ (associatedBundleMk G Q Y z.1 z.2) = _ at h₀
      change a₁ (associatedBundleMk G Q Y z.1 z.2) = _ at h₁
      rw [h₀, h₁]
      exact (e₀.apply_symm_apply _).trans (e₁.apply_symm_apply _).symm
  let forward (p : I × Ct) : Split :=
    ⟨p.2.proj,
      p.2.snd.comp ((1 - (p.1 : ℝ)) • H₀.lift p.2.proj + (p.1 : ℝ) • H₁.lift p.2.proj),
      verticalCotangentRestriction q p.2.proj p.2.snd⟩
  exact exists_properHomotopy_of_inverseCylinder a₀ a₁ e₀ e₁ e forward
    (fun p ↦ congrArg Prod.snd (cylinder.choose_spec.1 p))
    cylinder.choose_spec.2.1 cylinder.choose_spec.2.2 hcommon

end AtiyahSinger
