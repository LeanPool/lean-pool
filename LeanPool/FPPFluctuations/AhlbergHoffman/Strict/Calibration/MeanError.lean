/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.BoxAverage
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.AverageIntegrals

/-! # The error in the mean of a finite-box potential

Maximizing over the whole closed box gives a nonnegative error controlled by the boundary-mean
quantity.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem abs_sum_sub_sum_le {ι : Type*} (q : ι → ℝ)
    {S T W : Finset ι} (hS : S ⊆ W) (hT : T ⊆ W) (hcard : S.card = T.card)
    {δ : ℝ} (hq : ∀ z ∈ W, 0 ≤ q z ∧ q z ≤ δ) :
    |∑ z ∈ S, q z - ∑ z ∈ T, q z| ≤ δ * ((W.card - S.card : ℕ) : ℝ) := by
  classical
  have hmono (V : Finset ι) (hV : V ⊆ W) :
      ∑ z ∈ V, q z ≤ ∑ z ∈ W, q z :=
    Finset.sum_le_sum_of_subset_of_nonneg hV (fun z hz _ => (hq z hz).1)
  have hrem (V : Finset ι) (hV : V ⊆ W) :
      ∑ z ∈ W, q z - ∑ z ∈ V, q z ≤ δ * ((W.card - V.card : ℕ) : ℝ) := by
    rw [← Finset.sum_sdiff hV, add_sub_cancel_right]
    calc
      _ ≤ ∑ _z ∈ W \ V, δ :=
        Finset.sum_le_sum fun z hz => (hq z (Finset.mem_sdiff.mp hz).1).2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hV, mul_comm]
  have hS' := hmono S hS
  have hT' := hmono T hT
  have hS'' := hrem S hS
  have hT'' := hrem T hT
  rw [← hcard] at hT''
  exact abs_le.mpr ⟨by linarith only [hT', hS''], by linarith only [hS', hT'']⟩

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem integrable_boxPotential (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (h : Plane →L[ℝ] ℝ) (N : ℕ) (x : ℤ × ℤ) :
    Integrable (fun ω => boxPotential h N ω x) P :=
  integrable_finitePotential h _ _ x (fun y _ => Shape.integrable_passageTime hPF hmin x y)

/-- Expected difference between the box potential and its prescribed linear mean. -/
def meanError (h : Plane →L[ℝ] ℝ) (P : Measure Config) (N : ℕ) (x : ℤ × ℤ) : ℝ :=
  ∫ ω, boxPotential h N ω x - h (toPlane x) ∂P

omit [IsProbabilityMeasure P] in
theorem meanError_nonneg (h : Plane →L[ℝ] ℝ) (N : ℕ)
    {x : ℤ × ℤ} (hx : x ∈ vertexBox N) : 0 ≤ meanError h P N x :=
  integral_nonneg fun ω => sub_nonneg.mpr (le_boxPotential h N ω hx)

theorem meanError_le (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (h : Plane →L[ℝ] ℝ) (hdom : ∀ u, h u ≤ μ.val u)
    (N : ℕ) {x : ℤ × ℤ} (hx : x ∈ vertexBox N) :
    meanError h P N x ≤ ∫ ω, boundaryDeviation μ ω (2 * N) ∂P := by
  calc
    _ ≤ ∫ ω, boundaryDeviation μ (Shape.shift x ω) (2 * N) ∂P := by
      apply integral_mono ((integrable_boxPotential hPF hmin h N x).sub (integrable_const _))
        ((Shape.measurePreserving_shift hPF x).integrable_comp_of_integrable
          (BoundaryMean.integrable_boundaryDeviation hPF hmin μ (2 * N)))
      exact fun ω => boxPotential_sub_le h hdom N ω hx
    _ = _ := (Shape.measurePreserving_shift hPF x).integral_comp'
      (fun ω : Config => boundaryDeviation μ ω (2 * N))

theorem integral_finiteState_increment (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (h : Plane →L[ℝ] ℝ) (n : ℕ) (z u : ℤ × ℤ) :
    (∫ ω, finiteState h n z ω (incrementIndex 0 u) ∂P) =
      h (toPlane u) + meanError h P (2 * (n + 1)) (z + u) -
        meanError h P (2 * (n + 1)) z := by
  have hi x := integrable_boxPotential hPF hmin h (2 * (n + 1)) x
  simp only [finiteState, incrementIndex, zero_add, add_comm u z]
  rw [integral_sub (hi _) (hi _)]
  simp only [meanError, integral_sub (hi _) (integrable_const _), integral_const, probReal_univ,
    one_smul]
  rw [R413.toPlane_add, map_add]
  ring

theorem integral_averaged_increment (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (h : Plane →L[ℝ] ℝ) (n : ℕ) (u : ℤ × ℤ) :
    (∫ ξ, ξ (incrementIndex 0 u) ∂averagedLaw h P n) - h (toPlane u) =
      ((vertexBox n).card : ℝ)⁻¹ *
        (∑ z ∈ vertexBox n, meanError h P (2 * (n + 1)) (z + u) -
          ∑ z ∈ vertexBox n, meanError h P (2 * (n + 1)) z) := by
  rw [integral_averagedLaw h P n (f := fun ξ : State => ξ (incrementIndex 0 u))
    (measurable_pi_apply _) (fun z _ => by
      simpa only [finiteState, incrementIndex, zero_add] using
        (integrable_boxPotential hPF hmin h (2 * (n + 1)) (u + z)).sub'
          (integrable_boxPotential hPF hmin h (2 * (n + 1)) z))]
  simp_rw [integral_finiteState_increment hPF hmin, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : ((vertexBox n).card : ℝ) ≠ 0 := by
    exact_mod_cast card_vertexBox_ne_zero n
  field_simp
  ring

end AhlbergHoffman.Strict.Calibration
