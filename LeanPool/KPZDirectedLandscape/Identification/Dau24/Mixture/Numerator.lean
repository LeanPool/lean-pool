/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Window
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.SplitPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.PrefixPath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGibbsBridgePrefixAC
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.TwoTimeSplit
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.PrefixDrift

/-! # U7m, steps N1–N3: the window increment against the outer-avoidance event

DAU24-PLAN §2.6 (N1–N3), in the form used with a Gibbs window `[-S, S]` and the interior
window `[0, T]` (Dau24 §3: `[-s, s]` and `[0, t]`). Let `G` be the rate-2 Brownian bridge on
`[-S, S]` from `x` to `y`, `g` a continuous wall, and

* `jAvoid S T g = {X | g < X on J}`, `J = [-S, 0] ∪ [T, S]` (Dau24 `NI(g, J)`);
* `midIncr X = (u ↦ X(u) - X(0))` on `[0, ℓ]`, `ℓ < T`;
* `midDrift X = (X(T) - X(0)) / T`.

Then (`bridge_jAvoid_midIncr_le`)

`G(jAvoid ∩ {midIncr ∈ U}) ≤ sqrt(T / (T - ℓ)) ∫_{jAvoid} P(W + midDrift(X)·id ∈ U) G(dX)`.

Proof: the two-time split `dau24_bridge_two_time_split` (DAU-BBM2) at `0 < T` — `jAvoid` is an
event of the outer path and the window increment a functional of the middle bridge — and the
prefix bound `dau24_bridge_prefix_le_drifted` (MIX-PFX). -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs KPZIdentification.Dau24.Interface
  KPZIdentification.Dau24.Toolkit

variable {S : ℝ} {T ℓ : ℝ≥0}

/-- Avoidance of the wall `g` on `J = [-S, 0] ∪ [T, S]` (Dau24 `NI(g, J)`). -/
@[expose] def jAvoid (S T : ℝ) (g : C(ℝ, ℝ)) : Set C(Icc (-S) S, ℝ) :=
  {X | ∀ u : Icc (-S) S, (u.1 ≤ 0 ∨ T ≤ u.1) → g u < X u}

/-- The increments `u ↦ X(u) - X(0)` on `[0, ℓ]` of a path on `[-S, S]`. -/
@[expose] noncomputable def midIncr (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (hℓT : ℓ ≤ T)
    (X : C(Icc (-S) S, ℝ)) : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) :=
  centerPrefix ℓ (prefixPath hℓT (dau24SplitMid hS0 hTS X))

/-- The point `0` of `[-S, S]`. -/
@[expose] def ptZero (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) : Icc (-S) S :=
  ⟨0, hS0, (T.coe_nonneg).trans hTS⟩

/-- The point `T` of `[-S, S]`. -/
@[expose] def ptT (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) : Icc (-S) S :=
  ⟨T, hS0.trans T.coe_nonneg, hTS⟩

/-- The mean slope `(X(T) - X(0)) / T` of a path on the interior window. -/
@[expose] noncomputable def midDrift (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S)
    (X : C(Icc (-S) S, ℝ)) : ℝ :=
  (X (ptT hS0 hTS) - X (ptZero hS0 hTS)) / T

theorem midIncr_apply (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (hℓT : ℓ ≤ T)
    (X : C(Icc (-S) S, ℝ)) (u : Icc (0 : ℝ) (ℓ : ℝ)) :
    midIncr hS0 hTS hℓT X u = X ⟨u.1, hS0.trans u.2.1,
      u.2.2.trans ((show (ℓ : ℝ) ≤ T from hℓT).trans hTS)⟩ - X (ptZero hS0 hTS) := rfl

theorem measurable_midIncr (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (hℓT : ℓ ≤ T) :
    Measurable (midIncr hS0 hTS hℓT) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem measurable_midDrift (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) :
    Measurable (midDrift hS0 hTS) :=
  ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).div_const _

/-- `jAvoid` is a Borel set. -/
theorem measurableSet_jAvoid (g : C(ℝ, ℝ)) : MeasurableSet (jAvoid S T g) := by
  have h : jAvoid S T g = ⋂ u : Icc (-S) S, {X : C(Icc (-S) S, ℝ) |
      (u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1) → g u < X u} := by
    ext X; simp [jAvoid]
  -- Countable reduction is not needed: the set is open on the compact set `J`.
  have : CompactSpace (Icc (-S) S) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hK : IsCompact {u : Icc (-S) S | u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1} :=
    (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val) |>.isCompact
  have hU : IsOpen {f : C(Icc (-S) S, ℝ) |
      MapsTo f {u : Icc (-S) S | u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1} (Ioi 0)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Ioi
  have hc : Continuous fun X : C(Icc (-S) S, ℝ) => X - g.restrict (Icc (-S) S) :=
    continuous_id.sub continuous_const
  rw [h, ← (show {X : C(Icc (-S) S, ℝ) | MapsTo (X - g.restrict (Icc (-S) S))
      {u : Icc (-S) S | u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1} (Ioi 0)} = ⋂ u : Icc (-S) S,
      {X : C(Icc (-S) S, ℝ) | (u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1) → g u < X u} by
    ext X
    simp only [MapsTo, mem_ofPred_eq, mem_Ioi, ContinuousMap.sub_apply,
      ContinuousMap.restrict_apply, sub_pos, mem_iInter])]
  exact (hU.preimage hc).measurableSet

/-- The outer path of the two-time split agrees with the path on `J`, so `jAvoid` is an event
of the outer path. -/
theorem splitOuter_mem_jAvoid_iff (hS0 : -S ≤ 0) (hT : (0 : ℝ) < T) (hTS : (T : ℝ) ≤ S)
    (g : C(ℝ, ℝ)) (X : C(Icc (-S) S, ℝ)) :
    dau24SplitOuter hS0 hT hTS X ∈ jAvoid S T g ↔ X ∈ jAvoid S T g := by
  have heq : ∀ u : Icc (-S) S, (u.1 ≤ 0 ∨ (T : ℝ) ≤ u.1) →
      dau24SplitOuter hS0 hT hTS X u = X u := by
    rintro u (hu | hu)
    · exact dau24SplitOuter_apply_of_le hS0 hT hTS X u hu
    · exact dau24SplitOuter_apply_of_ge hS0 hT hTS X u hu
  simp only [jAvoid, mem_ofPred_eq]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [heq u hu]

/-- The rate-2 Wiener segment with drift: `centerPrefix` of a started segment plus drift is the
drifted window path, almost surely. -/
private theorem lintegral_center_drifted (x σ : ℝ) {U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)}
    (hU : MeasurableSet U) :
    ∫⁻ w, U.indicator 1 (centerPrefix ℓ (brownianSegment ℓ x w + dau24DriftPath ℓ σ))
      ∂(scaledPathLaw 2 standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) =
      driftedWienerWindowLaw ℓ σ U := by
  have hz : ∀ᵐ w ∂(scaledPathLaw 2 standardWienerPathLaw : Measure C(ℝ≥0, ℝ)), w 0 = 0 := by
    change ∀ᵐ w ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
      (fun w => Real.sqrt ((2 : ℝ≥0) : ℝ) • w), w 0 = 0
    apply (ae_map_iff (show AEMeasurable (fun w : C(ℝ≥0, ℝ) =>
      Real.sqrt ((2 : ℝ≥0) : ℝ) • w) _ from (by fun_prop))
      (show MeasurableSet {w : C(ℝ≥0, ℝ) | w 0 = 0} from
        (ContinuousMap.measurable_eval 0) (measurableSet_singleton 0))).2
    filter_upwards [standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
    simp [hw]
  simp only [driftedWienerWindowLaw]
  rw [Measure.map_apply (measurable_driftedWienerPath ℓ σ) hU, ← lintegral_indicator_one
    ((measurable_driftedWienerPath ℓ σ) hU)]
  apply lintegral_congr_ae
  filter_upwards [hz] with w hw
  have hpath : centerPrefix ℓ (brownianSegment ℓ x w + dau24DriftPath ℓ σ) =
      brownianSegment ℓ 0 w + u7mDrift ℓ σ := by
    ext u
    simp only [centerPrefix, brownianSegment, dau24DriftPath, u7mDrift, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    have h0 : w ⟨0, le_rfl⟩ = 0 := hw
    rw [h0]
    ring
  rw [hpath]
  rfl

/-- **N1–N3 (bridge part).** For the rate-2 bridge `G` on `[-S, S]` from `x` to `y`, a wall
`g`, `0 < ℓ < T ≤ S` and a Borel set `U` of window paths,
`G(jAvoid ∩ {midIncr ∈ U}) ≤ sqrt(T / (T - ℓ)) ∫_{jAvoid} P(W + midDrift(X)·id ∈ U) G(dX)`. -/
theorem bridge_jAvoid_midIncr_le (hS : -S < S) (hS0 : -S ≤ 0) (hT : (0 : ℝ) < T)
    (hTS : (T : ℝ) ≤ S) (hℓT : ℓ < T) (x y : ℝ) (g : C(ℝ, ℝ))
    {U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)} (hU : MeasurableSet U) :
    (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (jAvoid S T g ∩ midIncr hS0 hTS hℓT.le ⁻¹' U) ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - ℓ : ℝ≥0) : ℝ))) *
        ∫⁻ X in jAvoid S T g, driftedWienerWindowLaw ℓ (midDrift hS0 hTS X) U
          ∂(brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
            Measure C(Icc (-S) S, ℝ)) := by
  set G := (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
    Measure C(Icc (-S) S, ℝ))
  set c := ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - ℓ : ℝ≥0) : ℝ)))
  have hJ := measurableSet_jAvoid (S := S) (T := T) g
  -- The middle-piece test and its measurability.
  let U' : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {Z | centerPrefix ℓ (prefixPath hℓT.le Z) ∈ U}
  have hcp : Measurable (centerPrefix ℓ) := ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hU' : MeasurableSet U' := (hcp.comp (measurable_prefixPath hℓT.le)) hU
  let F : C(Icc (-S) S, ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ≥0∞ :=
    fun p => (jAvoid S T g).indicator 1 p.1 * U'.indicator 1 p.2
  have hF : Measurable F :=
    ((measurable_one.indicator hJ).comp measurable_fst).mul
      ((measurable_one.indicator hU').comp measurable_snd)
  have hsplit := dau24_bridge_two_time_split 2 hS hS0 hT hTS x y F hF
  -- The left side is the split integral of `F`.
  have hlhs : G (jAvoid S T g ∩ midIncr hS0 hTS hℓT.le ⁻¹' U) =
      ∫⁻ X, F (dau24SplitOuter hS0 hT hTS X, dau24SplitMid hS0 hTS X) ∂G := by
    rw [← lintegral_indicator_one (hJ.inter (measurable_midIncr hS0 hTS hℓT.le hU))]
    refine lintegral_congr fun X => ?_
    have h1 : (jAvoid S T g).indicator (1 : C(Icc (-S) S, ℝ) → ℝ≥0∞)
        (dau24SplitOuter hS0 hT hTS X) =
        (jAvoid S T g).indicator 1 X := by
      by_cases h : X ∈ jAvoid S T g
      · rw [indicator_of_mem h, indicator_of_mem ((splitOuter_mem_jAvoid_iff hS0 hT hTS g X).2 h)]
        rfl
      · rw [indicator_of_notMem h,
          indicator_of_notMem (mt (splitOuter_mem_jAvoid_iff hS0 hT hTS g X).1 h)]
    simp only [F]
    rw [h1, inter_indicator_one]
    rfl
  rw [hlhs, hsplit, ← lintegral_indicator hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  by_cases hX : X ∈ jAvoid S T g
  · rw [indicator_of_mem hX]
    simp only [F, indicator_of_mem ((splitOuter_mem_jAvoid_iff hS0 hT hTS g X).2 hX),
      Pi.one_apply, one_mul]
    -- The middle bridge: the prefix bound MIX-PFX.
    have hpfx := dau24_bridge_prefix_le_drifted 2 T ℓ (by norm_num) hT hℓT
      (X (dau24PtA hS0 hT hTS)) (X (dau24PtB hS0 hT hTS))
      (fun P => U.indicator 1 (centerPrefix ℓ P)) ((measurable_one.indicator hU).comp hcp)
    rw [lintegral_center_drifted _ _ hU] at hpfx
    exact hpfx
  · rw [indicator_of_notMem hX]
    simp only [F, indicator_of_notMem (mt (splitOuter_mem_jAvoid_iff hS0 hT hTS g X).1 hX),
      zero_mul, lintegral_zero, mul_zero, le_refl]

end KPZIdentification.Dau24.Mixture

end
