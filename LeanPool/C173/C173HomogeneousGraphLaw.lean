/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HomogeneousLawJoin
public import LeanPool.C173.C173HarmonicGraphReadout

/-! # C173 Homogeneous Graph Law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal Topology

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {T : ℝ}

/-- The literal matrix force is precisely the trap plus spring force of
the simple graph used in the continuum envelope. -/
theorem harmonicGraphForce_eq (G : SimpleGraph ι) [DecidableRel G.Adj] (α κ : ℝ)
    (x : ι → ℝ) (i : ι) :
    quarticForce (harmonicGraphMatrix G α κ) 0 0 x i =
      α * x i + κ * RootDensity.spring (G.adjMatrix ℝ) x i := by
  have h : quarticForce (harmonicGraphMatrix G α κ) 0 0 x i =
      (harmonicGraphMatrix G α κ *ᵥ x) i := by
    simp [quarticForce, Matrix.mulVec, dotProduct]
  rw [h, harmonicGraphMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [G.lapMatrix_mulVec_apply', G.neighborFinset_eq_filter, Finset.sum_filter]
  unfold RootDensity.spring
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hj]

/-- The physical graph form of the homogeneous path likelihood, from
the joint stopped-input law at successively larger radii. -/
theorem homogeneous_graph_likelihood_of_stopped_input [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H)
    (hstopped : ∀ R : ℕ, HasLaw
      (fun w ↦ correctedInput path u (NNReal.coe_nonneg H) (radiusStop path (R + 1 : ℕ) H w) w)
      (P'.map (target.horizonInput H))
      (P.withDensity (fun w ↦ ENNReal.ofReal (nativeStoppedWeight path u (R + 1 : ℕ) H w)))) :
    P'.map (target.stateSegment H) =
      (P.map (path.stateSegment H)).withDensity (fun p ↦ ENNReal.ofReal
        (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u p)) := by
  have hsym (i j : ι) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i :=
    (G.isSymm_adjMatrix (α := ℝ)).apply j i
  have hpos (i j : ι) : 0 ≤ G.adjMatrix ℝ i j := by
    by_cases hij : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij]
  exact homogeneous_full_likelihood_of_stopped_input path hsym hpos hα hκ hu hT
    (harmonicGraphForce_eq G α κ) target hH hstopped

/-- The observed homogeneous likelihood on the literal unweighted path,
with the conditional kernel fixed at the harmonic reference. -/
theorem homogeneous_graph_observed_of_stopped_input [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H)
    (hstopped : ∀ R : ℕ, HasLaw
      (fun w ↦ correctedInput path u (NNReal.coe_nonneg H) (radiusStop path (R + 1 : ℕ) H w) w)
      (P'.map (target.horizonInput H))
      (P.withDensity (fun w ↦ ENNReal.ofReal (nativeStoppedWeight path u (R + 1 : ℕ) H w)))) :
    let Q := P.map (path.stateSegment H)
    let r := fun p ↦ ENNReal.ofReal
      (statePathWeight (NNReal.coe_nonneg H) (harmonicGraphMatrix G α κ) T u p)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    (P'.map (target.stateSegment H)).map obs =
      (Q.map obs).withDensity (fun v ↦ ∫⁻ x, r x ∂condDistrib id obs Q v) := by
  dsimp only
  have hQ : IsFiniteMeasure (P.map (path.stateSegment H)) := inferInstance
  exact Call16.observed_of_full_likelihood
    (ENNReal.measurable_ofReal.comp (continuous_statePathWeight _ _ _ _).measurable)
    (homogeneous_graph_likelihood_of_stopped_input G hα hκ hu hT path target hH hstopped)

end
end C173
