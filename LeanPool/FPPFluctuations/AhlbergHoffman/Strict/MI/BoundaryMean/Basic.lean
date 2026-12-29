/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Moments
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Travel.Lemma3

/-!
# Finite vertex-box deviations

These lemmas concern the supremum over vertices in the definition of `MIBoundaryMean`, for every
nonnegative real radius.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

/-- Every bounded coordinate box contains only finitely many lattice vertices. -/
theorem finite_vertexBox (L : ℝ≥0) :
    {z : ℤ × ℤ | ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)}.Finite := by
  let N : ℤ := ⌈(L : ℝ)⌉₊
  apply (Set.finite_Icc ((-N, -N) : ℤ × ℤ) (N, N)).subset
  intro z hz
  have h0 : |z.1| ≤ N := by
    have hr := (hz 0).trans (Nat.le_ceil (L : ℝ))
    change |(z.1 : ℝ)| ≤ (⌈(L : ℝ)⌉₊ : ℝ) at hr
    exact_mod_cast hr
  have h1 : |z.2| ≤ N := by
    have hr := (hz 1).trans (Nat.le_ceil (L : ℝ))
    change |(z.2 : ℝ)| ≤ (⌈(L : ℝ)⌉₊ : ℝ) at hr
    exact_mod_cast hr
  exact ⟨⟨(abs_le.1 h0).1, (abs_le.1 h1).1⟩,
    ⟨(abs_le.1 h0).2, (abs_le.1 h1).2⟩⟩

theorem bddAbove_boundaryDeviation (μ : PlaneNorm) (ω : Config) (L : ℝ≥0) :
    BddAbove (range (fun y : {z : ℤ × ℤ // ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)} =>
      |(passageTime ω 0 y.val : ℝ) - μ.val (toPlane y.val)|)) := by
  have : Finite {z : ℤ × ℤ // ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)} :=
    (finite_vertexBox L).to_subtype
  exact (Set.finite_range _).bddAbove

theorem boundaryDeviation_nonneg (μ : PlaneNorm) (ω : Config) (L : ℝ≥0) :
    0 ≤ boundaryDeviation μ ω L := by
  have h0 : ∀ i : Fin 2, |toPlane (0 : ℤ × ℤ) i| ≤ (L : ℝ) := by
    intro i
    fin_cases i <;> simp [toPlane]
  exact (abs_nonneg _).trans (le_ciSup (bddAbove_boundaryDeviation μ ω L) ⟨0, h0⟩)

theorem boundaryDeviation_le {μ : PlaneNorm} {ω : Config} {L : ℝ≥0} {C : ℝ}
    (h : ∀ z : ℤ × ℤ, (∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)) →
      |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| ≤ C) :
    boundaryDeviation μ ω L ≤ C := by
  have : Nonempty {z : ℤ × ℤ // ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)} :=
    ⟨⟨0, by intro i; fin_cases i <;> simp [toPlane]⟩⟩
  exact ciSup_le fun z => h z.val z.property

theorem boundaryDeviation_mono (μ : PlaneNorm) (ω : Config) :
    Monotone (boundaryDeviation μ ω) := by
  intro L M hLM
  apply boundaryDeviation_le
  intro z hz
  exact le_ciSup (bddAbove_boundaryDeviation μ ω M)
    ⟨z, fun i => (hz i).trans (NNReal.coe_le_coe.2 hLM)⟩

theorem measurable_boundaryDeviation (μ : PlaneNorm) (L : ℝ≥0) :
    Measurable (fun ω => boundaryDeviation μ ω L) :=
  Measurable.iSup fun y => continuous_abs.measurable.comp
    ((Shape.measurable_passageTime_real 0 y.val).sub_const _)

theorem integrable_boundaryDeviation {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (L : ℝ≥0) : Integrable (fun ω => boundaryDeviation μ ω L) P := by
  classical
  let B := {z : ℤ × ℤ | ∀ i : Fin 2, |toPlane z i| ≤ (L : ℝ)}
  let : Fintype B := (finite_vertexBox L).fintype
  have hi : Integrable (fun ω => ∑ z : B,
      |(passageTime ω 0 z.val : ℝ) - μ.val (toPlane z.val)|) P :=
    integrable_finsetSum _ fun z _ =>
      ((Shape.integrable_passageTime hP hMoment 0 z.val).sub (integrable_const _)).abs
  apply hi.mono' (measurable_boundaryDeviation μ L).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (boundaryDeviation_nonneg μ ω L)]
  apply boundaryDeviation_le
  intro z hz
  have hsum := Finset.single_le_sum (s := (Finset.univ : Finset B)) (f := fun y : B =>
    |(passageTime ω 0 y.val : ℝ) - μ.val (toPlane y.val)|)
    (fun y _ => abs_nonneg _) (Finset.mem_univ ⟨z, hz⟩)
  exact hsum

/-- A cofinite shape error has a global affine bound with arbitrarily small slope. -/
theorem exists_error_bound {μ : PlaneNorm} {ω : Config}
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℤ × ℤ,
      |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| ≤ ε * ‖toPlane z‖ + C := by
  classical
  let S := {z : ℤ × ℤ | ¬ (|(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| /
    ‖toPlane z‖ < ε)}
  have hS : S.Finite := (eventually_cofinite.1 (h.eventually (gt_mem_nhds hε)))
  let C := ∑ z ∈ insert 0 hS.toFinset,
    |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun z => ?_⟩
  by_cases hz : z ∈ insert 0 hS.toFinset
  · exact (Finset.single_le_sum (f := fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)|) (fun _ _ => abs_nonneg _) hz).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le (norm_nonneg _)))
  · have hz0 : z ≠ 0 := fun heq => hz (by simp [heq])
    have hnorm : 0 < ‖toPlane z‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hz0)
    have hzS : z ∉ S := fun hm => hz (Finset.mem_insert_of_mem (hS.mem_toFinset.2 hm))
    have he : |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| < ε * ‖toPlane z‖ :=
      (div_lt_iff₀ hnorm).1 (not_not.1 hzS)
    exact he.le.trans (le_add_of_nonneg_right hC)

/-- Uniform shape convergence implies vanishing normalized vertex-box error,
for all nonnegative real radii. -/
theorem tendsto_boundaryDeviation_div {μ : PlaneNorm} {ω : Config}
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0)) :
    Tendsto (fun L : ℝ≥0 => boundaryDeviation μ ω L / (L : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := exists_error_bound h (show 0 < ε / 8 by positivity)
  let R : ℝ≥0 := (max 1 (C / (ε / 4))).toNNReal
  refine ⟨R, fun L hRL => ?_⟩
  have hR : (R : ℝ) = max 1 (C / (ε / 4)) :=
    Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))
  have hL1 : 1 ≤ (L : ℝ) := (le_max_left _ _).trans (hR ▸ (NNReal.coe_le_coe.2 hRL))
  have hL : 0 < (L : ℝ) := zero_lt_one.trans_le hL1
  have hCL : C ≤ (ε / 4) * L := by
    have hc := (le_max_right _ _).trans (hR ▸ (NNReal.coe_le_coe.2 hRL))
    exact (div_le_iff₀ (show 0 < ε / 4 by positivity)).1 hc |>.trans_eq (mul_comm _ _)
  have hD : boundaryDeviation μ ω L ≤ (ε / 4) * L + C := by
    apply boundaryDeviation_le
    intro z hz
    have hn : ‖toPlane z‖ ≤ 2 * L := by
      have hh := R413.norm_le_abs_add_abs (toPlane z)
      linarith only [hh, hz 0, hz 1]
    exact (hbound z).trans (by nlinarith only [hn, hε])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (boundaryDeviation_nonneg μ ω L) hL.le), div_lt_iff₀ hL]
  nlinarith only [hD, hCL, hL, hε]

/-- Almost-sure boundary convergence on the single uniform shape event. -/
theorem ae_tendsto_boundaryDeviation_div {P : Measure Config} {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℝ≥0 => boundaryDeviation μ ω L / (L : ℝ)) atTop (𝓝 0) :=
  hμ.mono fun _ h => tendsto_boundaryDeviation_div h

end AhlbergHoffman.Strict.BoundaryMean
