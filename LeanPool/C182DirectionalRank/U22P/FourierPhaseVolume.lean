/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.FourierSpinKernel
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The physical scalar Fourier restriction feature and its basis-independent
phase-space mass. Both measures can be the finite Lebesgue restrictions to
the aperture and the pocket. No rate or particle law is assumed. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V MeasureTheory Filter Set
open scoped Topology InnerProductSpace
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D]
/-- The bounded band wave at point `p`, regarded as a vector in L². -/
def waveVec (μ : Measure D) [IsFiniteMeasure μ] (R : ℝ) (p : D) : Lp ℂ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℂ (bandWave R p)

theorem waveVec_norm (μ : Measure D) [IsFiniteMeasure μ] (R : ℝ) (p : D) :
    ‖waveVec μ R p‖^2 = μ.real univ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),waveVec,← bandKernel_eq_wave_inner,bandKernel_diag]
  rfl

theorem continuous_waveVec (μ : Measure D) [IsFiniteMeasure μ] (R : ℝ) :
    Continuous (waveVec μ R) := by
  refine continuous_iff_continuousAt.mpr (fun q => ?_)
  have h : Continuous (fun p => 2*μ.real univ - 2*(bandKernel μ R p q).re) :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_bandKernel μ R).comp (continuous_id.prodMk continuous_const))))
  have e (p : D) : ‖waveVec μ R p-waveVec μ R q‖ =
      Real.sqrt (2*μ.real univ - 2*(bandKernel μ R p q).re) := by
    calc
      _ = Real.sqrt (‖waveVec μ R p-waveVec μ R q‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        apply congrArg Real.sqrt
        rw [@norm_sub_sq ℂ,waveVec_norm,waveVec_norm]
        change _ - 2*(inner ℂ _ _).re + _ = _
        simp only [waveVec,← bandKernel_eq_wave_inner]
        ring
  have cont : Continuous (fun p => ‖waveVec μ R p-waveVec μ R q‖) := by
    simpa only [e] using h.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using (cont.continuousAt (x := q)).tendsto

theorem waveVec_parseval {ι : Type*} (μ : Measure D) [IsFiniteMeasure μ]
    (R : ℝ) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (p : D) :
    HasSum (fun i => ‖inner ℂ (b i) (waveVec μ R p)‖^2) (μ.real univ) := by
  let w := waveVec μ R p
  have h := ((b.hasSum_inner_mul_inner w w).mapL Complex.reCLM)
  have k (i : ι) : (inner ℂ w (b i) * inner ℂ (b i) w).re = ‖inner ℂ (b i) w‖^2 := by
    calc
      _ = ((starRingEnd ℂ) (inner ℂ (b i) w) * inner ℂ (b i) w).re := by rw [inner_conj_symm]
      _ = _ := by rw [RCLike.conj_mul]; norm_cast
  have kr : (inner ℂ w w).re = μ.real univ :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm.trans (waveVec_norm μ R p)
  simpa only [Function.comp_def,Complex.reCLM_apply,k,kr,w] using h

theorem fourierPhaseVolume {ι : Type*} [Countable ι] (μ ν : Measure D) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (R : ℝ) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (c : ℝ) :
    HasSum (fun i => c * ∫ p, ‖inner ℂ (b i) (waveVec μ R p)‖^2 ∂ν)
      (c * (ν.real univ * μ.real univ)) := by
  let f := fun i p => ‖inner ℂ (b i) (waveVec μ R p)‖^2
  have pt (p) : HasSum (fun i => f i p) (μ.real univ) := waveVec_parseval μ R b p
  have pass := hasSum_integral_of_dominated_convergence (μ := ν) (F := f) (f := fun _ => μ.real
      univ) f
    (fun i => ((continuous_const.inner (continuous_waveVec μ R)).norm.pow 2).aestronglyMeasurable)
    (fun i => .of_forall (fun p => (abs_of_nonneg (sq_nonneg _)).le))
    (.of_forall (fun p => (pt p).summable))
    (by simpa only [(pt _).tsum_eq] using (integrable_const (μ := ν) (μ.real univ)))
    (.of_forall pt)
  simpa [f,integral_const,smul_eq_mul] using pass.mul_left c

end U22P
