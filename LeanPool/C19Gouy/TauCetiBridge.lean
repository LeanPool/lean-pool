/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Observation
public import TauCeti.Analysis.PDE.Schrodinger.Gaussian
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Independent Schrödinger Gaussian target

The unchanged native update gives a one-axis, carrier-referenced central
readout. The target here is TauCeti's actual Schrödinger propagator acting on
a positive-width Schwartz Gaussian on the real line. An Lp element has no
canonical pointwise value at zero; we certify its unique continuous
representative before evaluating a center. -/

@[expose] public section

namespace Gouy

open Complex Filter MeasureTheory
open scoped Topology SchwartzMap

noncomputable section

/-- A positive-width Gaussian evolved by the independently formalized
Schrödinger propagator, as an L2 equivalence class. -/
def tauGaussianEvolution (c : ℝ) (hc : 0 < c) (T : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.schrodingerPropagator ℂ T
    ((SchwartzMap.gaussian (b := c) (by simpa using hc) : 𝓢(ℝ, ℂ)).toLp 2)

/-- The explicit continuous Gaussian representative of the evolved L2 class. -/
def tauGaussianProfile (c T x : ℝ) : ℂ :=
  (1 + 4 * (c : ℂ) * (T : ℂ) * I) ^ (-(1 : ℂ) / 2) *
    Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2 /
      (1 + 4 * (c : ℂ) * (T : ℂ) * I))

/-- A continuous function representing the actual independent propagator. -/
def IsTauGaussianRepresentative (c : ℝ) (hc : 0 < c) (T : ℝ)
    (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ (tauGaussianEvolution c hc T : ℝ → ℂ) =ᵐ[volume] f

theorem tauGaussianProfile_continuous (c T : ℝ) : Continuous (tauGaussianProfile c T) := by
  unfold tauGaussianProfile
  fun_prop

set_option maxHeartbeats 1000000 in
-- Specializing the independent Lp Gaussian requires unfolding the SchwartzMap/Lp coercions.
/-- This is an actual direct use of the independent Gaussian theorem,
not a claim about a chosen pointwise representative of an arbitrary Lp element. -/
theorem tauGaussianProfile_represents (c : ℝ) (hc : 0 < c) (T : ℝ) :
    IsTauGaussianRepresentative c hc T (tauGaussianProfile c T) := by
  refine ⟨tauGaussianProfile_continuous c T, ?_⟩
  filter_upwards [TauCeti.coeFn_schrodingerPropagator_toLp_gaussian (E := ℝ) hc T] with x hx
  simpa only [tauGaussianEvolution, tauGaussianProfile, Module.finrank_self, Nat.cast_one] using hx

theorem tauGaussianRepresentative_unique (c : ℝ) (hc : 0 < c) (T : ℝ)
    (f : ℝ → ℂ) (hf : IsTauGaussianRepresentative c hc T f) :
    f = tauGaussianProfile c T :=
  Measure.eq_of_ae_eq (hf.2.symm.trans (tauGaussianProfile_represents c hc T).2)
    hf.1 (tauGaussianProfile_continuous c T)

theorem tauGaussianRepresentative_existsUnique (c : ℝ) (hc : 0 < c) (T : ℝ) :
    ∃! f : ℝ → ℂ, IsTauGaussianRepresentative c hc T f :=
  ⟨tauGaussianProfile c T, tauGaussianProfile_represents c hc T,
    fun f hf => tauGaussianRepresentative_unique c hc T f hf⟩

/-- The dimensionless Gouy time equals four times the Gaussian width
parameter times the independent Schrödinger time. -/
def tauSpreadingTime (c T : ℝ) : ℝ := 4 * c * T

theorem tauGaussianProfile_center (c T : ℝ) :
    tauGaussianProfile c T 0 =
      (1 + I * (tauSpreadingTime c T : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  have hw : (1 + 4 * (c : ℂ) * (T : ℂ) * I) =
      1 + I * (tauSpreadingTime c T : ℂ) := by
    unfold tauSpreadingTime
    push_cast
    ring
  rw [tauGaussianProfile, hw, norm_zero]
  simp only [ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, exp_zero, mul_one]
  congr 1
  ring

theorem tauGaussianProfile_initial_center (c : ℝ) : tauGaussianProfile c 0 0 = 1 := by
  rw [tauGaussianProfile_center]
  simp [tauSpreadingTime]

/-- Cancel the positive real initial Fourier normalization on the
principal complex power; the native negative temporal phase gives +i·time
in the Gaussian denominator, matching exp(iTΔ), not its conjugate. -/
theorem gaussianRatio_eq_tauCenter (c T : ℝ) :
    gaussianRatio (tauSpreadingTime c T) =
      tauGaussianProfile c T 0 / tauGaussianProfile c 0 0 := by
  let w : ℂ := 1 + I * (tauSpreadingTime c T : ℂ)
  have hwarg : w.arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.1
      (Complex.mem_slitPlane_iff.2 (Or.inl (by simp [w, mul_re])))).1
  have hpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [tauGaussianProfile_center, tauGaussianProfile_initial_center, div_one]
  rw [gaussianRatio, gaussianReadout_eq, gaussianReadout_eq 0]
  simp only [ofReal_zero, mul_zero, add_zero, div_one]
  change ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) /
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) = w ^ (-(1 / 2 : ℂ))
  rw [div_eq_mul_inv (Real.pi : ℂ) w,
    Complex.ofReal_mul_cpow Real.pi_pos.le,
    Complex.inv_cpow w _ hwarg, Complex.cpow_neg]
  field_simp [hpi]

/-- Native normalized center converges to the normalized center of ANY
continuous representative of the actual TauCeti Gaussian propagator.
This rejects arbitrary changes of the Lp function at a single point. -/
theorem native_gouy_to_tauceti_center (c : ℝ) (hc : 0 < c) (T : ℝ)
    (ht : 0 < tauSpreadingTime c T) (ht' : tauSpreadingTime c T ≤ 1)
    (f f0 : ℝ → ℂ) (hf : IsTauGaussianRepresentative c hc T f)
    (hf0 : IsTauGaussianRepresentative c hc 0 f0) :
    f0 0 = 1 ∧ f 0 ≠ 0 ∧
      Tendsto (fun level => packetReadout (beamStep (tauSpreadingTime c T) level)
        (beamWidth level) (beamTick level)) atTop (𝓝 (f 0 / f0 0)) := by
  rw [tauGaussianRepresentative_unique c hc T f hf,
    tauGaussianRepresentative_unique c hc 0 f0 hf0]
  refine ⟨tauGaussianProfile_initial_center c, ?_, ?_⟩
  · have hn := gaussianRatio_ne_zero (tauSpreadingTime c T)
    rw [gaussianRatio_eq_tauCenter, tauGaussianProfile_initial_center, div_one] at hn
    exact hn
  · rw [← gaussianRatio_eq_tauCenter]
    exact native_gouy_limit ht ht'

/-- The physical scope remains one resolved Gaussian axis in the native
free tangent sector. This is principal phase comparison, not an assertion
of general propagator convergence. -/
theorem native_gouy_to_tauceti_angle (c : ℝ) (hc : 0 < c) (T : ℝ)
    (ht : 0 < tauSpreadingTime c T) (ht' : tauSpreadingTime c T ≤ 1)
    (f f0 : ℝ → ℂ) (hf : IsTauGaussianRepresentative c hc T f)
    (hf0 : IsTauGaussianRepresentative c hc 0 f0) :
    (f 0 / f0 0).arg = -Real.arctan (tauSpreadingTime c T) / 2 ∧
      Tendsto (fun level => (packetReadout (beamStep (tauSpreadingTime c T) level)
        (beamWidth level) (beamTick level)).arg) atTop (𝓝 ((f 0 / f0 0).arg)) := by
  have htarget : f 0 / f0 0 = gaussianRatio (tauSpreadingTime c T) := by
    rw [tauGaussianRepresentative_unique c hc T f hf,
      tauGaussianRepresentative_unique c hc 0 f0 hf0, gaussianRatio_eq_tauCenter]
  rw [htarget, gaussianRatio_arg]
  exact ⟨rfl, native_gouy_angle ht ht'⟩

/-- At width parameter c=1 and Schrödinger time T=1/4, the native
spreading time is exactly one. The independent center is nonzero,
with arbitrarily accurate nonzero native integer-tick witnesses. -/
theorem native_tauceti_one_spreading_witness {tolerance : ℝ} (he : 0 < tolerance)
    (f f0 : ℝ → ℂ) (hf : IsTauGaussianRepresentative 1 (by norm_num) (1 / 4) f)
    (hf0 : IsTauGaussianRepresentative 1 (by norm_num) 0 f0) :
    ∃ firstResolution : ℕ, ∀ level ≥ firstResolution,
      let reading := packetReadout (beamStep 1 level) (beamWidth level) (beamTick level)
      ‖reading‖ > ‖f 0 / f0 0‖ / 2 ∧
        ‖reading - f 0 / f0 0‖ < tolerance ∧
        |reading.arg - (-Real.pi / 8)| < tolerance := by
  have htarget : f 0 / f0 0 = gaussianRatio 1 := by
    rw [tauGaussianRepresentative_unique 1 (by norm_num) (1 / 4) f hf,
      tauGaussianRepresentative_unique 1 (by norm_num) 0 f0 hf0,
      ← gaussianRatio_eq_tauCenter]
    norm_num [tauSpreadingTime]
  rw [htarget]
  exact finite_tick_eighth_phase he

end

end Gouy
