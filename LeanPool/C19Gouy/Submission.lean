/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy
meta import LeanPoolLinters.Challenge

/-! # Gouy phase of a freely diffracting Gaussian wave packet -/

challenge_pair

open Gouy Filter
open scoped Topology

/-- The exact native Gaussian readout converges with integer tick timing. -/
public theorem problem_native_gouy_limit :
    ∀ {time : ℝ}, 0 < time → time ≤ 1 →
    Tendsto (fun level => packetReadout (beamStep time level) (beamWidth level) (beamTick level))
      atTop (𝓝 (gaussianReadout time / gaussianReadout 0)) :=
  Gouy.native_gouy_limit

/-- One fixed orbit has uniform phase and nonvanishing amplitude through every certified tick.
-/
public theorem problem_certified_window_angle :
    ∀ (two : Bool) (n : ℕ), n ≤ beamTick 99900 →
    ‖fixedReadout two 99900 n‖ ≥ 49 / 100 ∧
      |(fixedReadout two 99900 n).arg - windowAngle two (elapsedSpread 99900 n)| ≤ 1 / 500 :=
  Gouy.certified_window_angle

/-- The one-axis endpoint resolves minus pi over eight. -/
public theorem problem_explicit_one_axis_tick :
    ‖fixedReadout false 99900 (10 ^ 20)‖ ≥ 49 / 100 ∧
      |(fixedReadout false 99900 (10 ^ 20)).arg + Real.pi / 8| ≤ 1 / 500 :=
  Gouy.explicit_one_axis_tick

/-- The two-axis endpoint resolves minus pi over four. -/
public theorem problem_explicit_two_axis_tick :
    ‖fixedReadout true 99900 (10 ^ 20)‖ ≥ 49 / 100 ∧
      |(fixedReadout true 99900 (10 ^ 20)).arg + Real.pi / 4| ≤ 1 / 500 :=
  Gouy.explicit_two_axis_tick

/-- The actual independent Gaussian evolution has a unique continuous representative. -/
public theorem problem_tauGaussianRepresentative_existsUnique :
    ∀ (c : ℝ) (hc : 0 < c) (T : ℝ),
      ∃! f : ℝ → ℂ, IsTauGaussianRepresentative c hc T f :=
  Gouy.tauGaussianRepresentative_existsUnique

/-- Native normalized Gaussian center converges to the independent propagator center. -/
public theorem problem_native_gouy_to_tauceti_center :
    ∀ (c : ℝ) (hc : 0 < c) (T : ℝ)
      (_ : 0 < tauSpreadingTime c T) (_ : tauSpreadingTime c T ≤ 1)
      (f f0 : ℝ → ℂ) (_ : IsTauGaussianRepresentative c hc T f)
      (_ : IsTauGaussianRepresentative c hc 0 f0),
      f0 0 = 1 ∧ f 0 ≠ 0 ∧
        Tendsto (fun level => packetReadout (beamStep (tauSpreadingTime c T) level)
          (beamWidth level) (beamTick level)) atTop (𝓝 (f 0 / f0 0)) :=
  Gouy.native_gouy_to_tauceti_center

/-- The principal phase matches the actual independent Gaussian representative. -/
public theorem problem_native_gouy_to_tauceti_angle :
    ∀ (c : ℝ) (hc : 0 < c) (T : ℝ)
      (_ : 0 < tauSpreadingTime c T) (_ : tauSpreadingTime c T ≤ 1)
      (f f0 : ℝ → ℂ) (_ : IsTauGaussianRepresentative c hc T f)
      (_ : IsTauGaussianRepresentative c hc 0 f0),
      (f 0 / f0 0).arg = -Real.arctan (tauSpreadingTime c T) / 2 ∧
        Tendsto (fun level => (packetReadout (beamStep (tauSpreadingTime c T) level)
          (beamWidth level) (beamTick level)).arg) atTop (𝓝 ((f 0 / f0 0).arg)) :=
  Gouy.native_gouy_to_tauceti_angle

/-- At one spreading time a nonzero native integer-tick witness
    approaches the independent center. -/
public theorem problem_native_tauceti_one_spreading_witness :
    ∀ {tolerance : ℝ} (_ : 0 < tolerance)
      (f f0 : ℝ → ℂ) (_ : IsTauGaussianRepresentative 1 (by norm_num) (1 / 4) f)
      (_ : IsTauGaussianRepresentative 1 (by norm_num) 0 f0),
      ∃ firstResolution : ℕ, ∀ level ≥ firstResolution,
        let reading := packetReadout (beamStep 1 level) (beamWidth level) (beamTick level)
        ‖reading‖ > ‖f 0 / f0 0‖ / 2 ∧
          ‖reading - f 0 / f0 0‖ < tolerance ∧
          |reading.arg - (-Real.pi / 8)| < tolerance :=
  Gouy.native_tauceti_one_spreading_witness
