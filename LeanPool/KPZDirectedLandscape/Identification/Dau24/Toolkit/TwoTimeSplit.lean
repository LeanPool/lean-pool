/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.SplitPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.SplitGauss
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dau24 toolkit: the two-time split of a Brownian bridge (DAU-BBM2)

Plan node DAU-BBM2 (DAU24-PLAN §4.1; used in Dau24 Lemma 3.1, dau 782–840: "conditional on
`B|[-s,0] ∪ [t,s]`, the law of `B|[0,t]` is that of independent Brownian bridges").

For the variance-`v` bridge `μ` on `[s, t]` from `x` to `y` and `s ≤ a < b ≤ t`: the joint law
of the outer path (`dau24SplitOuter`, equal to the path on `[s, a] ∪ [b, t]`) and the middle piece
(`dau24SplitMid`, the restriction to `[a, b]`) is the law of the outer path, followed by an
independent variance-`v` bridge on `[a, b]` between the values at `a` and `b`:

`∫ F(outer X, mid X) dμ(X) = ∫ ∫ F(outer X, Z) d bridge_{[a,b]}(X a, X b)(Z) dμ(X)`.

Proof: the middle piece is its chord plus the middle noise (`dau24SplitMid_eq`); the noise is
independent of the outer path and is a centered bridge on `[a, b]` (`SplitGauss`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

variable {s t a b : ℝ}

private theorem measurable_chord (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) :
    Measurable (fun o : C(Set.Icc s t, ℝ) =>
      brownianBridgePath hab (o (dau24PtA hsa hab hbt)) (o (dau24PtB hsa hab hbt)) 0) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun ρ => ?_
  simp only [dau24_brownianBridgePath_zero_apply]
  fun_prop

private theorem measurable_mid (hsa : s ≤ a) (hbt : b ≤ t) :
    Measurable (dau24SplitMid (s := s) (t := t) (a := a) (b := b) hsa hbt) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

/-- **DAU-BBM2.** Two-time split of the variance-`v` bridge on `[s, t]` at `s ≤ a < b ≤ t`:
given the outer path, the middle piece is an independent bridge on `[a, b]` between the values
at `a` and `b`. -/
theorem dau24_bridge_two_time_split (v : ℝ≥0) (hst : s < t) (hsa : s ≤ a) (hab : a < b)
    (hbt : b ≤ t) (x y : ℝ) (F : C(Set.Icc s t, ℝ) × C(Set.Icc a b, ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ X, F (dau24SplitOuter hsa hab hbt X, dau24SplitMid hsa hbt X)
      ∂(brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ))) =
    ∫⁻ X, (∫⁻ Z, F (dau24SplitOuter hsa hab hbt X, Z)
      ∂(brownianBridgeLaw hab (X (dau24PtA hsa hab hbt)) (X (dau24PtB hsa hab hbt))
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ)))
      ∂(brownianBridgeLaw hst x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)) := by
  set W := (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
  set pa := dau24PtA hsa hab hbt
  set pb := dau24PtB hsa hab hbt
  set Φ := fun w : C(ℝ≥0, ℝ) => brownianBridgePath hst x y (Real.sqrt (v : ℝ) • w)
  have mΦ : Measurable Φ := dau24_measurable_brownianBridgePath_smul hst x y (Real.sqrt (v : ℝ))
  set O := fun w => dau24SplitOuter hsa hab hbt (Φ w)
  set N := fun w => dau24SplitNoise hsa hab hbt (Φ w)
  have mO : Measurable O := (dau24_measurable_splitOuter hsa hab hbt).comp mΦ
  have mN : Measurable N := (dau24_measurable_splitNoise hsa hab hbt).comp mΦ
  set chord := fun o : C(Set.Icc s t, ℝ) => brownianBridgePath hab (o pa) (o pb) 0
  have mchord : Measurable chord := measurable_chord hsa hab hbt
  set G : C(Set.Icc s t, ℝ) × C(Set.Icc a b, ℝ) → ℝ≥0∞ := fun p => F (p.1, chord p.1 + p.2)
  have mG : Measurable G :=
    hF.comp (measurable_fst.prodMk ((mchord.comp measurable_fst).add measurable_snd))
  set H := fun o => ∫⁻ n, G (o, n) ∂(W.map N)
  have mH : Measurable H := mG.lintegral_prod_right'
  -- The inner integral is the bridge integral between the values of `o` at `a` and `b`.
  have hH (o : C(Set.Icc s t, ℝ)) : H o = ∫⁻ Z, F (o, Z)
      ∂(brownianBridgeLaw hab (o pa) (o pb) (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc a b, ℝ)) := by
    have mGo : Measurable (fun n => G (o, n)) := mG.comp (measurable_const.prodMk measurable_id)
    simp only [H]
    rw [dau24_split_noise_law hst hsa hab hbt x y (Real.sqrt (v : ℝ)),
      dau24_brownianBridgeLaw_scaled_eq_map,
      lintegral_map mGo (dau24_measurable_brownianBridgePath_smul hab 0 0 (Real.sqrt (v : ℝ))),
      lintegral_map (show Measurable (fun Z => F (o, Z)) from
        hF.comp (measurable_const.prodMk measurable_id))
        (dau24_measurable_brownianBridgePath_smul hab _ _ (Real.sqrt (v : ℝ)))]
    congr 1
    funext w
    simp only [G, chord]
    rw [dau24_brownianBridgePath_eq_add_chord hab (o pa) (o pb) (Real.sqrt (v : ℝ) • w), add_comm]
  -- Rewrite both sides as Wiener integrals.
  have mL : Measurable (fun X => F (dau24SplitOuter hsa hab hbt X, dau24SplitMid hsa hbt X)) :=
    hF.comp ((dau24_measurable_splitOuter hsa hab hbt).prodMk (measurable_mid hsa hbt))
  have hR : ∀ X : C(Set.Icc s t, ℝ), (∫⁻ Z, F (dau24SplitOuter hsa hab hbt X, Z)
      ∂(brownianBridgeLaw hab (X pa) (X pb) (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc a b, ℝ))) = H (dau24SplitOuter hsa hab hbt X) := by
    intro X
    rw [hH, dau24SplitOuter_apply_ptA, dau24SplitOuter_apply_ptB]
  simp_rw [hR]
  rw [dau24_brownianBridgeLaw_scaled_eq_map, lintegral_map mL mΦ,
    lintegral_map (show Measurable (fun X => H (dau24SplitOuter hsa hab hbt X)) from
      mH.comp (dau24_measurable_splitOuter hsa hab hbt))
      (dau24_measurable_brownianBridgePath_smul hst x y (Real.sqrt (v : ℝ)))]
  have hL (w : C(ℝ≥0, ℝ)) : F (dau24SplitOuter hsa hab hbt (Φ w), dau24SplitMid hsa hbt (Φ w)) =
      G (O w, N w) := by
    simp only [G, chord, O, N]
    rw [dau24SplitMid_eq, dau24SplitOuter_apply_ptA, dau24SplitOuter_apply_ptB]
  simp_rw [hL]
  -- Independence turns the joint law into the product law.
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map mO.aemeasurable mN.aemeasurable).1
    (dau24_split_indep hst hsa hab hbt x y (Real.sqrt (v : ℝ)))
  rw [← lintegral_map mG (mO.prodMk mN), hprod, lintegral_prod _ mG.aemeasurable,
    ← lintegral_map mH mO]

end KPZIdentification.Dau24.Toolkit
