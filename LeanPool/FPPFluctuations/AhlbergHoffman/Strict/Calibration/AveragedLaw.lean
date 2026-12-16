/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.BoxPotential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.WeakLimit
import Mathlib.MeasureTheory.Measure.Module

/-! # The averaged joint laws of weights and finite-potential increments -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

/-- Coordinates of a calibration state, indexed by edges and ordered vertex pairs. -/
@[reducible] def Index : Type := Edge ⊕ ((ℤ × ℤ) × (ℤ × ℤ))
/-- An array recording the edge weights and real increments of a calibration. -/
@[reducible] def State : Type := Index → ℝ

/-- The coordinate of the edge weight at `e`. -/
def weightIndex (e : Edge) : Index := Sum.inl e
/-- The coordinate of the increment from `x` to `y`. -/
def incrementIndex (x y : ℤ × ℤ) : Index := Sum.inr (x, y)

/-- Translate the edge or vertex-pair index by the lattice vector `z`. -/
def shiftIndex (z : ℤ × ℤ) : Index → Index
  | .inl e => .inl (Bridge.edgeShift z e)
  | .inr (x, y) => .inr (x + z, y + z)

/-- Pull back a calibration state along the translation of its coordinates. -/
def shiftState (z : ℤ × ℤ) (ξ : State) : State := fun i => ξ (shiftIndex z i)

/-- Recover the nonnegative edge weights from the weight coordinates. -/
def environment (ξ : State) : Config := fun e => Real.toNNReal (ξ (weightIndex e))

theorem continuous_shiftState (z : ℤ × ℤ) : Continuous (shiftState z) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_environment : Continuous environment :=
  continuous_pi fun _ => continuous_real_toNNReal.comp (continuous_apply _)

/-- The translated weight field and finite-box potential increments at offset `z`. -/
def finiteState (h : Plane →L[ℝ] ℝ) (n : ℕ) (z : ℤ × ℤ) (ω : Config) : State
  | .inl e => Shape.shift z ω e
  | .inr (x, y) => boxPotential h (2 * (n + 1)) ω (y + z) -
      boxPotential h (2 * (n + 1)) ω (x + z)

theorem measurable_finiteState (h : Plane →L[ℝ] ℝ) (n : ℕ) (z : ℤ × ℤ) :
    Measurable (finiteState h n z) := by
  apply measurable_pi_iff.2
  intro i
  rcases i with e | ⟨x, y⟩
  · exact ((measurable_pi_apply e).comp (Shape.shift z).measurable).coe_nnreal_real
  · exact (measurable_boxPotential h _ _).sub (measurable_boxPotential h _ _)

theorem environment_finiteState (h : Plane →L[ℝ] ℝ) (n : ℕ) (z : ℤ × ℤ) (ω : Config) :
    environment (finiteState h n z ω) = Shape.shift z ω := by
  funext e
  change Real.toNNReal ((Shape.shift z ω e : ℝ≥0) : ℝ) = _
  exact Real.toNNReal_coe

theorem shiftState_finiteState (h : Plane →L[ℝ] ℝ) (n : ℕ)
    (z u : ℤ × ℤ) (ω : Config) :
    shiftState u (finiteState h n z ω) = finiteState h n (z + u) ω := by
  funext i
  rcases i with e | ⟨x, y⟩
  · have hs := congrArg (fun η : Config => (η e : ℝ)) (Shape.shift_shift z u ω)
    simpa only [shiftState, shiftIndex, finiteState, Shape.shift_apply_apply] using hs
  · simp only [shiftState, shiftIndex, finiteState, add_assoc, add_comm u z]

/-- Average the translated finite-state laws uniformly over the vertex box. -/
def averagedLaw (h : Plane →L[ℝ] ℝ) (P : Measure Config) (n : ℕ) : Measure State :=
  ((vertexBox n).card : ℝ≥0∞)⁻¹ •
    ∑ z ∈ vertexBox n, P.map (finiteState h n z)

theorem averagedLaw_apply (h : Plane →L[ℝ] ℝ) (P : Measure Config) (n : ℕ)
    {A : Set State} (hA : MeasurableSet A) :
    averagedLaw h P n A = ((vertexBox n).card : ℝ≥0∞)⁻¹ *
      ∑ z ∈ vertexBox n, P ((finiteState h n z) ⁻¹' A) := by
  simp only [averagedLaw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun z _ => Measure.map_apply (measurable_finiteState h n z) hA

theorem card_vertexBox_ne_zero (n : ℕ) : (vertexBox n).card ≠ 0 :=
  Finset.card_ne_zero.mpr (vertexBox_nonempty n)

theorem averagedLaw_probability (h : Plane →L[ℝ] ℝ) (P : Measure Config)
    [IsProbabilityMeasure P] (n : ℕ) : IsProbabilityMeasure (averagedLaw h P n) := by
  constructor
  rw [averagedLaw_apply h P n MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast card_vertexBox_ne_zero n)
    (ENNReal.natCast_ne_top _)

/-- The uniform finite-box law packaged as a probability measure. -/
def averagedProbability (h : Plane →L[ℝ] ℝ) (P : Measure Config) [IsProbabilityMeasure P]
    (n : ℕ) : ProbabilityMeasure State :=
  ⟨averagedLaw h P n, averagedLaw_probability h P n⟩

theorem map_environment_averagedLaw {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (h : Plane →L[ℝ] ℝ) (n : ℕ) : (averagedLaw h P n).map environment = P := by
  ext A hA
  rw [Measure.map_apply continuous_environment.measurable hA,
    averagedLaw_apply h P n (continuous_environment.measurable hA)]
  have heq z : (finiteState h n z) ⁻¹' (environment ⁻¹' A) = (Shape.shift z) ⁻¹' A := by
    ext ω
    simp only [mem_preimage, environment_finiteState]
  simp_rw [heq, (Shape.measurePreserving_shift hPF _).measure_preimage hA.nullMeasurableSet]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast card_vertexBox_ne_zero n) (ENNReal.natCast_ne_top _),
    one_mul]

end AhlbergHoffman.Strict.Calibration
