/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicReadout
public import LeanPool.C173.C173PhysicalSolutionGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! The harmonic initial law for the literal graph Laplacian and observed path. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace C173.RootDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The printed harmonic stiffness, using Mathlib's degree-minus-adjacency Laplacian. -/
def harmonicGraphMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (α κ : ℝ) :
    Matrix ι ι ℝ :=
  α • 1 + κ • G.lapMatrix ℝ

theorem harmonicGraphMatrix_row (G : SimpleGraph ι) [DecidableRel G.Adj] (α κ : ℝ) (i : ι) :
    ∑ j, harmonicGraphMatrix G α κ i j = α := by
  have h : harmonicGraphMatrix G α κ *ᵥ (1 : ι → ℝ) = fun _ ↦ α := by
    have hL := G.lapMatrix_mulVec_one_eq_zero ℝ
    simp only [harmonicGraphMatrix, add_mulVec, smul_mulVec, one_mulVec, hL, smul_zero, add_zero]
    funext i
    exact mul_one α
  simpa [Matrix.mulVec, dotProduct] using congrFun h i

theorem harmonicGraphMatrix_symm (G : SimpleGraph ι) [DecidableRel G.Adj] (α κ : ℝ) (i j : ι) :
    harmonicGraphMatrix G α κ i j = harmonicGraphMatrix G α κ j i := by
  have hL := (G.isSymm_lapMatrix ℝ).apply j i
  by_cases hil : i = j
  · subst j
    rfl
  · simp [harmonicGraphMatrix, hil, Ne.symm hil, hL]

theorem harmonicGraphMatrix_coercive (G : SimpleGraph ι) [DecidableRel G.Adj]
    (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (x : ι → ℝ) :
    (α / 2) * radiusSq x ≤ quarticPotential 0 0 (harmonicGraphMatrix G α κ) x := by
  have hL : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hQ : quarticPotential 0 0 (harmonicGraphMatrix G α κ) x =
      (x ⬝ᵥ (harmonicGraphMatrix G α κ *ᵥ x)) / 2 := by
    simp only [quarticPotential, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div,
      add_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm : x ⬝ᵥ x = radiusSq x := by
    simp only [dotProduct, radiusSq, pow_two]
  rw [hQ, harmonicGraphMatrix, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul]
  nlinarith only [mul_nonneg hκ hL]

/-- The initial evaluation on the literal observed graph path has its printed normalized law. -/
theorem harmonic_graph_observed_initial_standard_normal {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [Nonempty ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ T H : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hH : 0 < H)
    (path : GibbsQuarticPath Q (harmonicGraphMatrix G α κ) 0 0 T) :
    HasLaw
      (fun y : C(Pathwise.Horizon H, ℝ) ↦ y ⟨0, le_rfl, hH.le⟩ /
        Real.sqrt ((Fintype.card ι : ℝ) * T / α))
      (gaussianReal 0 1)
      (Q.map (fun w ↦ Pathwise.solutionReadout
        (path.horizonInput H w, path.shiftedSegment H w))) := by
  let y := fun w ↦ Pathwise.solutionReadout (path.horizonInput H w, path.shiftedSegment H w)
  let e := fun p : C(Pathwise.Horizon H, ℝ) ↦ p ⟨0, le_rfl, hH.le⟩ /
    Real.sqrt ((Fintype.card ι : ℝ) * T / α)
  have he : Measurable e := (continuous_eval_const _).measurable.div_const _
  have hread : Continuous (Pathwise.solutionReadout :
      Pathwise.SolutionTriple ι H → C(Pathwise.Horizon H, ℝ)) :=
    (ContinuousMap.continuous_postcomp Pathwise.unweightedReadout).comp
      (continuous_snd.add (continuous_snd.comp continuous_fst))
  have hy : AEMeasurable y Q := by
    apply hread.measurable.comp_aemeasurable
    exact (path.initial.aemeasurable.prodMk (path.forcingSegment_aemeasurable hH)).prodMk
      (path.shiftedSegment_aemeasurable hH)
  have h := harmonic_path_initial_standard_normal path (a := α / 2) (by positivity) hα hT
    (harmonicGraphMatrix_row G α κ) (harmonicGraphMatrix_symm G α κ)
    (harmonicGraphMatrix_coercive G α hκ)
  have hcomp : HasLaw (e ∘ y) (gaussianReal 0 1) Q := by
    apply h.congr
    filter_upwards [path.horizonReadout_ae_eval hH] with w hw
    change y w ⟨0, le_rfl, hH.le⟩ / _ = ObservedWords.scalarReadout (path.state 0 w) / _
    rw [hw ⟨0, le_rfl, hH.le⟩]
  exact ⟨he.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable he.aemeasurable hy).trans hcomp.map_eq⟩

end C173.RootDensity
