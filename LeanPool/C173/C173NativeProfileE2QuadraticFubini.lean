/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE2ActualForce
import Mathlib.Tactic.Linarith

/-! # Conditional Fubini for the exact native two-row quadratic clock -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal
namespace C173.Call47
open Pathwise Call40 Call44 Call38

/-- At a fixed actual observed path, the two spatial rows in a
quadratic cost can be integrated against the same original physical
clock in either order. The uniform bounds are native stationary
one-state moments, not a supremum of the stochastic path. -/
theorem nativeProfile_quadratic_clock_fubini {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T)
    (K : Matrix Site Site ℝ) (hK : K.PosDef)
    (path : GibbsQuarticPath P K 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (r s : Site → ℝ) (k : VertexKind) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let ν := vertexTimeMeasure H k
    let f (x : StatePath Site H) (t : Horizon (H : ℝ)) :=
      Call27.linearMode r (x t) * Call27.linearMode s (x t)
    Integrable (fun x ↦ ∫ t, f x t ∂ν) μ ∧
      (∫ x, (∫ t, f x t ∂ν) ∂μ) = ∫ t, (∫ x, f x t ∂μ) ∂ν := by
  let Q := P.map (path.stateSegment H)
  let γ := gibbsMeasure 0 0 K T
  let ν := vertexTimeMeasure H k
  let _ : IsFiniteMeasure ν := vertex_time_finite H k
  let _ : IsProbabilityMeasure γ := by
    change IsProbabilityMeasure (gibbsMeasure 0 0 K T)
    rw [← path.state_initial.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
  let μ := Q.map (shiftedPhysicalPath (ι := Site) y)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  have hμ : Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y = μ :=
    native_shifted_kernel_eq_map K path hH y
  have hMom (i : Site) : MemLp (fun z ↦ z i) 2 γ := by
    simpa [pow_one,γ] using harmonic_gibbs_coordinate_pow_memLp K hK hT i 1 2 (by decide)
  have hEv (t : Horizon (H : ℝ)) : HasLaw (fun x : StatePath Site H ↦ x t) γ Q :=
    native_harmonic_eval_stationary K hK hT path hind hH t
  let F (p : StatePath Site H × Horizon (H : ℝ)) :=
    Call27.linearMode r (p.1 p.2) * Call27.linearMode s (p.1 p.2)
  have hC : Continuous F := by
    have he : Continuous (fun p : StatePath Site H × Horizon (H : ℝ) ↦ p.1 p.2) :=
      continuous_fst.eval continuous_snd
    have hR (a : Site → ℝ) : Continuous (Call27.linearMode a) :=
      continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))
    exact ((hR r).comp he).mul ((hR s).comp he)
  let B := (∫ z, shiftedRowGauge r y z^2 ∂γ) + ∫ z, shiftedRowGauge s y z^2 ∂γ
  have hS (t : Horizon (H : ℝ)) :
      Integrable (fun x ↦ F (x,t)) μ ∧ (∫ x, ‖F (x,t)‖ ∂μ) ≤ B := by
    have hr := uniform_shifted_row_moment hEv r y 2 (by decide) hMom t
    have hs := uniform_shifted_row_moment hEv s y 2 (by decide) hMom t
    let f (x : StatePath Site H) := ‖Call27.linearMode r (x t)‖^2
    let g (x : StatePath Site H) := ‖Call27.linearMode s (x t)‖^2
    have hfg : Integrable (fun x ↦ f x+g x) μ := hr.1.add hs.1
    have hle (x : StatePath Site H) : ‖F (x,t)‖ ≤ f x+g x := by
      unfold F f g
      rw [norm_mul]
      nlinarith [sq_nonneg (‖Call27.linearMode r (x t)‖ - ‖Call27.linearMode s (x t)‖),
        sq_nonneg ‖Call27.linearMode r (x t)‖, sq_nonneg ‖Call27.linearMode s (x t)‖]
    have hI : Integrable (fun x ↦ F (x,t)) μ := hfg.mono'
      (hC.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall hle)
    refine ⟨hI,(integral_mono hI.norm hfg hle).trans ?_⟩
    have hf : Integrable f μ := hr.1
    have hg : Integrable g μ := hs.1
    rw [integral_add hf hg]
    exact add_le_add hr.2 hs.2
  have hI : Integrable F (μ.prod ν) :=
    integrable_prod_of_uniform_sections _ hC.aestronglyMeasurable B
      (fun t ↦ (hS t).1) (fun t ↦ (hS t).2)
  dsimp only
  rw [hμ]
  exact ⟨hI.integral_prod_left,integral_integral_swap hI⟩

end C173.Call47
