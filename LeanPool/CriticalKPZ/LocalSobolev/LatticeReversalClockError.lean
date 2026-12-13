/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Assembly.LatticeCentring
public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalPointwiseL1
public import LeanPool.CriticalKPZ.LocalSobolev.DistributionValuedLimits
import Mathlib.Tactic


/-! # Exact reversal errors along moving even clocks -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

namespace Critical2DKPZ.LocalSobolev

/-- Testing the pointwise exact-clock reversal estimate preserves its uniform bound, including
integrability, at a single specified pair of even clocks. -/
theorem eLpNorm_tested_kpzLattice_exactReverseClock_le (ϑ : ℝ) {N m L : ℕ}
    (hN : 0 < N) (hm : 1 ≤ m) (hmEven : Even m) (hLEven : Even L) (hmL : m ≤ L)
    (h₀ : Plane →ᵇ ℝ) (φ : TestFn)
    (hcenter : |kpzLatticeCentring ϑ N ((m : ℝ) / N) -
      ∫ ζ, Real.log (pointToPlane (criticalBeta ϑ N) 0 m 0 ζ) ∂disorderLaw| ≤
        (criticalBeta ϑ N) ^ 2 / 2) :
    eLpNorm (fun ω => ∫ x, φ x * (kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
      kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ x
        (PolymerCalculus.reversedDisorder L ω))) 1 disorderLaw ≤
      ENNReal.ofReal ((∫ x, |φ x|) *
        (|criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
          Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4))) := by
  let E : Plane → Disorder → ℝ := fun x ω =>
    kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
      kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ x
        (PolymerCalculus.reversedDisorder L ω)
  let B : ℝ := |criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
    Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4)
  have hmE : Measurable (Function.uncurry E) := by
    dsimp [E]
    exact measurable_kpzLattice_exactReverse_error ϑ hN hm hmEven hLEven hmL h₀
  have hpoint (x : Plane) := integral_abs_kpzLattice_sub_exactReverseField_le
    ϑ hN hm hmEven hLEven hmL h₀ x hcenter
  have hi (x : Plane) : Integrable (E x) disorderLaw := by
    apply (integrable_norm_iff ((hmE.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mp
    simpa only [E, Function.comp_def, Function.uncurry, id_eq, Real.norm_eq_abs] using
      (hpoint x).1
  have hb (x : Plane) : (∫ ω, |E x ω| ∂disorderLaw) ≤ B := by
    simpa only [E, B] using (hpoint x).2
  simpa only [E, B] using tested_eLpNorm_one_le E φ B hmE hi hb

/-- The tested exact-clock reversal error tends to zero even when the even clocks vary with
`N`, provided the reflected forward clock is eventually positive and no later than the horizon. -/
theorem tendsto_eLpNorm_tested_exactReverseField_error_of_movingClock (ϑ : ℝ)
    (m L : ℕ → ℕ) (h₀ : Plane →ᵇ ℝ) (φ : TestFn)
    (hmPos : ∀ᶠ N : ℕ in atTop, 1 ≤ m N)
    (hmEven : ∀ N, Even (m N)) (hLEven : ∀ N, Even (L N))
    (hmL : ∀ᶠ N : ℕ in atTop, m N ≤ L N) :
    Tendsto (fun N : ℕ => eLpNorm (fun ω => ∫ x, φ x *
      (kpzLattice ϑ N ((m N : ℝ) / N) h₀ x ω -
        kpzLatticeReversed ϑ N (((L N - m N : ℕ) : ℝ) / N) ((L N : ℝ) / N)
          h₀ x (PolymerCalculus.reversedDisorder (L N) ω))) 1 disorderLaw)
      atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun N => |criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
    Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => |b| + b ^ 2 + Real.sqrt (b ^ 2 + b ^ 4 / 4)) := by
      fun_prop
    have hh := hc.continuousAt.tendsto.comp
      (Critical2DKPZ.SHF.Moments.tendsto_criticalBeta_zero ϑ)
    simpa [R, Function.comp_def] using hh
  have hbound : ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun ω => ∫ x, φ x *
        (kpzLattice ϑ N ((m N : ℝ) / N) h₀ x ω -
          kpzLatticeReversed ϑ N (((L N - m N : ℕ) : ℝ) / N)
            ((L N : ℝ) / N) h₀ x (PolymerCalculus.reversedDisorder (L N) ω)))
        1 disorderLaw ≤ ENNReal.ofReal ((∫ x, |φ x|) * R N) := by
    filter_upwards [eventually_gt_atTop 0, hmPos, hmL] with N hN hmPosN hmLN
    have hcenter := Critical2DKPZ.Assembly.kpzLatticeCentring_clock_sub_logPointToPlane_le
      ϑ hN (hmEven N) hmPosN
    exact eLpNorm_tested_kpzLattice_exactReverseClock_le ϑ hN hmPosN
      (hmEven N) (hLEven N) hmLN h₀ φ hcenter
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((∫ x, |φ x|) * R N))
      atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hR.const_mul (∫ x, |φ x|))
    simpa [Function.comp_def, mul_comm] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hbound] with N hN
  exact hN

end Critical2DKPZ.LocalSobolev

end
