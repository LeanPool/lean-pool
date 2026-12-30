/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.PrefixPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.BrownianSegment
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration

/-!
# Dau24 toolkit: a bridge prefix against drifted Brownian motion (MIX-PFX)

Plan node MIX-PFX (DAU24-PLAN §2.6, step N2). Let `X` be a variance-`v` Brownian bridge on
`[0, T]` from `x` to `y`, and `0 ≤ a < T`. Then the law of `X` restricted to `[0, a]` has density
at most `sqrt (T / (T - a))` with respect to Brownian motion of rate `v` started at `x` with
drift `(y - x) / T`.

Proof: a bridge from `x` to `y` is the centered bridge plus its chord
(`dau24_brownianBridgePath_eq_add_chord`), and the centered case is the package's
`lintegral_prefix_brownianBridgeLaw_le_provider`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

/-- The linear drift path `u ↦ m * u` on `[0, a]`. -/
@[expose] noncomputable def dau24DriftPath (a : ℝ≥0) (m : ℝ) :
    C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) :=
  ⟨fun u => m * u.val, by fun_prop⟩

private theorem prefix_add {T a : ℝ≥0} (ha : a ≤ T)
    (X Y : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    prefixPath ha (X + Y) = prefixPath ha X + prefixPath ha Y := rfl

/-- **MIX-PFX.** The prefix on `[0, a]` of a variance-`v` bridge on `[0, T]` from `x` to `y` is
dominated, with factor `sqrt (T / (T - a))`, by rate-`v` Brownian motion from `x` with drift
`(y - x) / T`. -/
theorem dau24_bridge_prefix_le_drifted
    (v T a : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T) (x y : ℝ)
    (F : C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (prefixPath ha.le X)
      ∂(brownianBridgeLaw hT x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ≤
    ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) *
      ∫⁻ w, F (brownianSegment a x w + dau24DriftPath a ((y - x) / T))
        ∂(scaledPathLaw v standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
  set W := standardWienerPathLaw
  have hW := standardWienerPathLaw_isBrownian
  set c := brownianBridgePath hT x y 0
  -- Move the chord into the test function.
  let G : C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) → ℝ≥0∞ := fun P => F (P + prefixPath ha.le c)
  have hG : Measurable G := hF.comp (measurable_id.add_const _)
  have hshift : (∫⁻ X, F (prefixPath ha.le X)
      ∂(brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure _)) =
      ∫⁻ X, G (prefixPath ha.le X)
        ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw v W) : Measure _) := by
    rw [dau24_brownianBridgeLaw_scaled_eq_map, dau24_brownianBridgeLaw_scaled_eq_map]
    have mp : Measurable (prefixPath (T := T) ha.le) :=
      ContinuousMap.measurable_iff_eval.mpr (fun _ => ContinuousMap.measurable_eval _)
    have mxy := dau24_measurable_brownianBridgePath_smul hT x y (Real.sqrt (v : ℝ))
    have m00 := dau24_measurable_brownianBridgePath_smul hT 0 0 (Real.sqrt (v : ℝ))
    rw [lintegral_map (show Measurable (fun X => F (prefixPath ha.le X)) from hF.comp mp) mxy,
      lintegral_map (show Measurable (fun X => G (prefixPath ha.le X)) from hG.comp mp) m00]
    congr 1
    funext w
    simp only [G]
    rw [dau24_brownianBridgePath_eq_add_chord hT x y, prefix_add]
  rw [hshift]
  refine (lintegral_prefix_brownianBridgeLaw_le_provider W hW v T a hv hT ha G hG).trans
    (le_of_eq ?_)
  congr 2
  funext w
  simp only [G]
  congr 1
  ext u
  change 0 + w _ + brownianBridgePath hT x y 0 _ = x + w _ + (y - x) / T * u.val
  rw [dau24_brownianBridgePath_zero_apply]
  change 0 + w _ + (x + (u.val - 0) / ((T : ℝ) - 0) * (y - x)) = x + w _ + (y - x) / T * u.val
  ring

end KPZIdentification.Dau24.Toolkit
