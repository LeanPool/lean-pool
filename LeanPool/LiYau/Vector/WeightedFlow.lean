/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedField
public import LeanPool.LiYau.Vector.BracketHomogeneous

/-! # Smooth flows for weighted homogeneous systems from finite iteration -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]
variable {H X ι : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (κ → ℝ) H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {ψ : X ≃ₜ (κ → ℝ)}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {ν : Measure (κ → ℝ)} [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]



variable {σ : κ → ℕ}

local notation "J" => 𝓘(ℝ,κ → ℝ)
local notation "T" => 𝓘(ℝ,ℝ)

omit [ν.IsAddHaarMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] in
theorem inCoordinates_inverse (c : VolumeCoordinates I μ ν ψ)
    (v : Field I X) (x : κ → ℝ) :
    mfderiv J I ψ.symm x (inCoordinates ψ v x) = v.val (ψ.symm x) := by
  obtain ⟨y,rfl⟩ := ψ.surjective x
  unfold inCoordinates
  rw [ψ.symm_apply_apply]
  have k := mfderiv_comp_apply y ((c.inverse _).mdifferentiableAt (by simp))
    ((c.forward _).mdifferentiableAt (by simp)) (v.val y)
  refine k.symm.trans ?_
  rw [show ψ.symm ∘ ψ = id by ext; simp,mfderiv_id]
  rfl

omit [ν.IsAddHaarMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem DegreeOne.flows (d : DegreeOne V ψ (anisotropic σ))
    (c : VolumeCoordinates I μ ν ψ) (j : ∀ i, 0 < σ i) : LocalFlows V := by
  intro i x
  obtain ⟨G,g,e,h⟩ := (d.triangular c j i).flow (inCoordinates_smooth c _)
  let F : ℝ × X → X := fun p => ψ.symm (G (p.1,ψ p.2))
  have C : ContMDiff (ModelWithCorners.prod T I) I ∞ F :=
    c.inverse.comp (g.contMDiff.comp
      (contMDiff_fst.prodMk_space (c.forward.comp contMDiff_snd)))
  refine ⟨F,fun y => by simp [F,e],Eventually.of_forall fun p => ⟨C p,?_⟩⟩
  have a := (h p.1 (ψ p.2)).hasFDerivAt.hasMFDerivAt
  apply (HasMFDerivAt.comp p.1 (g:=ψ.symm) (f:=fun s => G (s,ψ p.2))
    ((c.inverse _).mdifferentiableAt (by simp)).hasMFDerivAt a).congr_mfderiv
  ext1
  change mfderiv J I ψ.symm (G (p.1,ψ p.2))
    ((1:ℝ) • inCoordinates ψ (V i) (G (p.1,ψ p.2))) = (1:ℝ) • _
  rw [one_smul,one_smul]
  exact inCoordinates_inverse c _ _


omit [BorelSpace X] [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem DegreeOne.accessible [I.Boundaryless] (d : DegreeOne V ψ (anisotropic σ))
    (c : VolumeCoordinates I μ ν ψ) (j : ∀ i, 0 < σ i)
    (b : BracketRank V (ψ.symm 0)) : Accessible V :=
  (d.flows c j).accessible (d.global_rank c j b)

/-- Weighted homogeneous case with rank only at the origin. Both smooth local
flows and the subunit metric are constructed before the two analytic inputs. -/
theorem DegreeOne.estimates [I.Boundaryless] [PreconnectedSpace X]
    (d : DegreeOne V ψ (anisotropic σ)) (c : VolumeCoordinates I μ ν ψ)
    (j : ∀ i, 0 < σ i) (b : BracketRank V (ψ.symm 0)) :
    letI := c.density.locallyFinite
    letI := (d.accessible c j b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ (Hypoelliptic μ W 0 → LocalInterior W 0 →
      ∃ B : ∀ i, Adjoint μ (W i) ((0 : ι → X → ℝ) i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales W δ M ∧ Estimates B p δ M) := by
  exact (d.flows c j).weighted d c j b

end
end LiYau.VectorForm
