/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import Mathlib.Probability.ProductMeasure

/-!
# Helpers for `prepare_tracking`

* `measurePreserving_shiftInput`: the translation `(ω, a) ↦ (ω ∘ edgeShift z, a ∘ U.shift z)` of the
input of a rule
  preserves the law `P ⊗ (product law of the field)`.
* `walkPoint_intCast_add_half`: the walk point at occurrence coordinate `i + 1/2` is the midpoint of
the `i`-th edge.
* `mem_stripEdges_of_tracking`: an edge whose untranslated midpoint is within the tracking radius of
the line
  `{t d}` lies in the strip of the line translated by `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

theorem toPlane_add_lattice (a z : ℤ × ℤ) : toPlane (a + z) = toPlane a + toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The translation of a rule input by a lattice vector preserves the input law. -/
theorem measurePreserving_shiftInput {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField)
    (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    MeasurePreserving
      (fun q : Config × (U.Index → U.Sample) =>
        (q.1 ∘ Bridge.edgeShift z, q.2 ∘ U.shift z))
      (P.prod (Measure.infinitePi U.law)) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have h1 : MeasurePreserving (fun ω : Config => ω ∘ Bridge.edgeShift z) P P := by
    simpa using Bridge.measurePreserving_edgeShift z hPF
  have h2 : MeasurePreserving (fun a : U.Index → U.Sample => a ∘ U.shift z)
      (Measure.infinitePi U.law) (Measure.infinitePi U.law) := by
    have heq : (fun a : U.Index → U.Sample => a ∘ U.shift z) =
        MeasurableEquiv.piCongrLeft (fun _ : U.Index => U.Sample) (U.shift z).symm := by
      funext a i
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      simp
    refine ⟨measurable_pi_iff.2 fun i => measurable_pi_apply (U.shift z i), ?_⟩
    rw [heq]
    have hlaw : (fun i => U.law ((U.shift z).symm i)) = U.law := by
      funext i
      have := U.law_shift z ((U.shift z).symm i)
      simpa using this.symm
    have := Measure.infinitePi_map_piCongrLeft (X := fun _ : U.Index => U.Sample) U.law
      (U.shift z).symm
    rwa [hlaw] at this
  exact h1.prod h2

/-- The walk point at occurrence coordinate `i + 1/2` is the midpoint of the `i`-th edge. -/
theorem walkPoint_intCast_add_half (p : ParametrizedWalk) (i : ℤ) :
    walkPoint p ((i : ℝ) + 1 / 2) =
      midpoint ℝ (toPlane (p.val.1 i)) (toPlane (p.val.1 (i + 1))) := by
  have hfl : ⌊(i : ℝ) + 1 / 2⌋ = i := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have h : (i : ℝ) + 1 / 2 - (i : ℝ) = 1 / 2 := by ring
  simp only [walkPoint, hfl, h, midpoint_eq_smul_add, smul_add, invOf_eq_inv]
  norm_num

theorem latticeConstant_nonneg {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) :
    0 ≤ latticeConstant g :=
  le_max_of_le_left (norm_nonneg _)

/-- An edge whose midpoint, after removing the translation `z`, is within the tracking radius of the
nominal line
lies in the strip of the translated line. -/
theorem mem_stripEdges_of_tracking {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+)
    (d : Plane) (z : ℤ × ℤ) (a b : ℤ × ℤ) (e : Edge) (he : e.val = s(a + z, b + z)) (t : ℝ)
    (ht : ‖g.frame ((1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b) - t • d)‖ ≤
      (g.s : ℝ) / 1000) :
    e ∈ stripEdges g n d z := by
  refine ⟨t, ?_⟩
  have hmid : edgeMidpoint e = midpoint ℝ (toPlane a) (toPlane b) + toPlane z := by
    unfold edgeMidpoint
    rw [he, Sym2.lift_mk]
    change midpoint ℝ (toPlane (a + z)) (toPlane (b + z)) = _
    rw [toPlane_add_lattice, toPlane_add_lattice]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hvec : (1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane z + t • d) =
      (1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b) - t • d := by
    rw [hmid, smul_add]
    abel
  rw [hvec]
  refine ht.trans (le_add_of_nonneg_right ?_)
  exact div_nonneg (latticeConstant_nonneg g) (Nat.cast_nonneg _)

end AhlbergHoffman.Strict.Improvement
