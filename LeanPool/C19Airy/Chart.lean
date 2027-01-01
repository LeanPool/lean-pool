/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Dispersion

/-! # Fourier chart integration -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus Set
open scoped Ehrenfest

/-- Ordinary Lebesgue measure on one Brillouin cell in turn coordinates. -/
def chartMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioc (-(1 / 2)) (1 / 2))

theorem torus_chart_preserving : MeasurePreserving toTorus chartMeasure volume := by
  unfold chartMeasure toTorus
  apply MeasureTheory.measurePreserving_pi
  intro i
  have h := UnitAddCircle.measurePreserving_mk (-(1 / 2 : ℝ))
  have hm : @MeasureSpace.volume (AddCircle (1 : ℝ)) (AddCircle.measureSpace 1) =
      AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [hm] at h
  have heq : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rwa [heq] at h

/-- Transfer a native spectral measurement to the real chart, with precisely
the Haar normalization used by Ehrenfest. -/
theorem chart_integral (f : Torus → ℂ) (hf : Continuous f) :
    (∫ x : Torus, f x) = ∫ u, f (toTorus u) ∂chartMeasure := by
  rw [← torus_chart_preserving.map_eq]
  exact MeasureTheory.integral_map torus_chart_preserving.measurable.aemeasurable
    (hf.stronglyMeasurable.aestronglyMeasurable)

theorem chart_packet (dt : ℝ) (F : Spectrum) (n : ℕ) (site : CubicSite) :
    packetAt dt F n site = ∫ u,
      phase (LeanDirac.latticePhase (radians u) site) *
      (timeRoot dt (energySq (toTorus u)) ^ n * F (toTorus u)) ∂chartMeasure := by
  rw [packetAt, synthesis_integral]
  have hc : Continuous (fun x : Torus => mFourier site x * spectrumAt dt F n x) :=
    (mFourier site).continuous.mul (spectrumAt dt F n).continuous
  rw [chart_integral _ hc]
  simp_rw [monomial_on_lift, phase]
  rfl

end
end C19Airy
