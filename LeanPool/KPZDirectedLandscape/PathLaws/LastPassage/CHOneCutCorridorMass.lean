/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeSplitJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHUniformChordTube
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGaussianCorridorInterval

/-! # CH one cut corridor mass -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws PathLaws.BrownianBridgeGibbs
open scoped ENNReal

-- The right endpoint affects a chord by its elapsed-time fraction.
private theorem chord_compare {a b : ℝ} (hab : a < b) (x z m ρ : ℝ)
    (hρ : 0 < ρ) (p : C(Icc a b, ℝ))
    (hp : ‖p - brownianBridgePath hab x z (ContinuousMap.const NNReal 0)‖ < ρ / 2)
    (hz : |z - m| < ρ / 2) :
    ‖p - brownianBridgePath hab x m (ContinuousMap.const NNReal 0)‖ < ρ := by
  apply (ContinuousMap.norm_lt_iff _ hρ).2
  intro u
  have he : (p - brownianBridgePath hab x m (ContinuousMap.const NNReal 0)) u =
      (p - brownianBridgePath hab x z (ContinuousMap.const NNReal 0)) u +
        ((u : ℝ) - a) / (b - a) * (z - m) := by
    simp only [sub_apply, brownianBridgePath, ContinuousMap.coe_mk,
      ContinuousMap.const, sub_zero, mul_zero]
    ring
  have hu : 0 ≤ ((u : ℝ) - a) / (b - a) :=
      div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr hab).le
  have hu' : ((u : ℝ) - a) / (b - a) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right u.property.2
    a)
  have hb := (ContinuousMap.norm_coe_le_norm (p - brownianBridgePath hab x z (ContinuousMap.const
    NNReal 0)) u).trans_lt hp
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ |(p - brownianBridgePath hab x z (ContinuousMap.const NNReal 0)) u| +
      |((u : ℝ) - a) / (b - a) * (z - m)| := abs_add_le _ _
    _ ≤ |(p - brownianBridgePath hab x z (ContinuousMap.const NNReal 0)) u| + |z - m| := by
      rw [abs_mul, abs_of_nonneg hu]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hu') _
    _ < ρ := by rw [Real.norm_eq_abs] at hb; linarith

-- The left endpoint affects a chord by the complementary fraction.
private theorem chord_compare_left {a b : ℝ} (hab : a < b) (y z m ρ : ℝ)
    (hρ : 0 < ρ) (p : C(Icc a b, ℝ))
    (hp : ‖p - brownianBridgePath hab z y (ContinuousMap.const NNReal 0)‖ < ρ / 2)
    (hz : |z - m| < ρ / 2) :
    ‖p - brownianBridgePath hab m y (ContinuousMap.const NNReal 0)‖ < ρ := by
  apply (ContinuousMap.norm_lt_iff _ hρ).2
  intro u
  have he : (p - brownianBridgePath hab m y (ContinuousMap.const NNReal 0)) u =
      (p - brownianBridgePath hab z y (ContinuousMap.const NNReal 0)) u +
        (1 - ((u : ℝ) - a) / (b - a)) * (z - m) := by
    simp only [sub_apply, brownianBridgePath, ContinuousMap.coe_mk,
      ContinuousMap.const, sub_zero, mul_zero]
    ring
  have hu : 0 ≤ ((u : ℝ) - a) / (b - a) :=
      div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr hab).le
  have hu' : ((u : ℝ) - a) / (b - a) ≤ 1 :=
      (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right u.property.2
    a)
  have hb := (ContinuousMap.norm_coe_le_norm (p - brownianBridgePath hab z y (ContinuousMap.const
    NNReal 0)) u).trans_lt hp
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ |(p - brownianBridgePath hab z y (ContinuousMap.const NNReal 0)) u| +
      |(1 - ((u : ℝ) - a) / (b - a)) * (z - m)| := abs_add_le _ _
    _ ≤ |(p - brownianBridgePath hab z y (ContinuousMap.const NNReal 0)) u| + |z - m| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu')]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) _
    _ < ρ := by rw [Real.norm_eq_abs] at hb; linarith

namespace PathLaws.DL
/-- The scalar two-cell corridor step used in the three-cell decomposition of
Corwin–Hammond Lemma 5.13, page 40. The exact joint law is
`ch_brownian_bridge_split_joint_law`; the centered piece masses come from
`ch_bridge_chord_tube_uniform_lower`, and the split-height mass from
`ch_gaussian_uniform_interval_lower`.

Here is the physical suffix substitution in that decomposition. After the
first cut at `ℓ + 1` has been observed, apply this theorem to the remaining
interval `[ℓ + 1, r]`, with endpoints `x = z` (the observed height) and `y`,
and interior cut at physical time `r - 1`. Thus `T = r - ℓ - 1`,
`s = (r - 1) - (ℓ + 1) = r - ℓ - 2`, and `T - s = 1`: the second cut is
one unit before `r`, and its elapsed suffix cut time is `r - ℓ - 2`.
The source's condition `r - ℓ - 2 ≥ 1` gives `s ≥ 1`; consequently
`s(T-s)/T = s/(s+1)` lies in `[1/2, 1]`, so the variance guards can be
taken as `vmin = 1/2` and `vmax = 1`. The bound `T ≤ U` is supplied when
the permitted pairs of endpoint intervals give a uniform upper bound on
`r - ℓ - 1`; this bounded-duration fact is an application-side obligation
when no such numerical `U` is fixed here.

For the Gaussian interval guard, choose the prescribed height `m` on the
actual corridor centerline at physical time `r - 1`, rather than at the
floor value `f(r-1)` when the floor differs from that centerline. Require
conditionally on the corridor application that the observed first-split
height `z` differs by at most `δ` from its centerline reference height at
`ℓ + 1`, and that the final endpoint `y` differs by at most `δ` from its
centerline reference height at `r`. By convexity, the affine interpolation
of these endpoint deviations at `r - 1` is at most `δ`. The source's corridor
conditions give the centerline slope at most `3K` on the first suffix cell
of length `s` and at most `K` on the final unit cell. Its remaining offset
from the affine interpolation at the cut is therefore bounded by
`(1 - s/T) * 3K*s + (s/T) * K ≤ 4K`, since `T = s + 1` and `s ≥ 1`.
Consequently
`|m - (z + s/T * (y-z))| ≤ 4K + δ`, so the required conditional mean
guard holds with `L = 4K + δ`.
These endpoint-deviation and slope bounds are conditional requirements on
the corridor application; if `K` does not bound the outer-ramp slope on that
row, the consuming packet must supply the actual outer-ramp bound. The
duration guard `T ≤ U` likewise follows from the bounded endpoint interval
pair. On a suffix the interior cut remains at physical time `r - 1`, not at
a time measured from the original left endpoint. -/
theorem ch_bridge_one_cut_corridor_mass_uniform
    (U L ρ vmin vmax : ℝ) (hU : 0 < U) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hvmin : 0 < vmin) (hvv : vmin ≤ vmax) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ {T s : NNReal} (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s)
        (hst : s < T) (_hTU : (T : ℝ) ≤ U) (x m y : ℝ),
        |m - (x + (s : ℝ) / T * (y - x))| ≤ L →
        vmin ≤ (s : ℝ) * ((T : ℝ) - s) / (T : ℝ) →
        (s : ℝ) * ((T : ℝ) - s) / (T : ℝ) ≤ vmax →
        q ≤ (brownianBridgeLaw hT x y standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
          {p | ‖prefixPath hst.le p -
            brownianBridgePath hs x m (ContinuousMap.const NNReal 0)‖ < ρ ∧
            ‖bridgeSuffix (c := s) p -
            brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst m y
              (ContinuousMap.const NNReal 0)‖ < ρ} := by
  classical
  -- Choose the three uniform masses before the duration and endpoint heights.
  have hr : 0 < ρ / 2 := by linarith
  obtain ⟨q₁, hq₁, hq₁le, htube⟩ := ch_bridge_chord_tube_uniform_lower U (ρ / 2) hU hr
  obtain ⟨q₂, hq₂, hq₂le, hgauss⟩ := ch_gaussian_uniform_interval_lower L (ρ / 2) vmin vmax hL hr
    hvmin hvv
  refine ⟨q₁ * (q₂ * q₁), ENNReal.mul_pos hq₁.ne' (ENNReal.mul_pos hq₂.ne' hq₁.ne').ne', ?_, ?_⟩
  · exact (mul_le_mul' hq₁le (mul_le_mul' hq₂le hq₁le)).trans (by simp)
  intro T s hT hs hst hTU x m y hm hvlo hvhi
  let cut : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hst.le⟩
  let pref := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    prefixPath hst.le p - brownianBridgePath hs x (p cut) (ContinuousMap.const NNReal 0)
  let suff := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    bridgeSuffix (c := s) p - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst (p cut) y
      (ContinuousMap.const NNReal 0)
  let F := fun p => (pref p, (p cut, suff p))
  let A : Set C(Icc (0 : ℝ) (s : ℝ), ℝ) := {p | ‖p‖ < ρ / 2}
  let B : Set ℝ := Ioo (m - ρ / 2) (m + ρ / 2)
  let C : Set C(Icc (s : ℝ) (T : ℝ), ℝ) := {p | ‖p‖ < ρ / 2}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hC : MeasurableSet C := measurableSet_lt (by fun_prop) measurable_const
  -- The observed pair of residuals and the split height is measurable.
  have hmF : Measurable F := by
    have hpre : Measurable pref := by
      have h : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => brownianBridgePath hs x (p cut)
        (ContinuousMap.const NNReal 0)) :=
        (continuous_brownianBridgePath_joint_provider hs).measurable.comp
          ((measurable_const.prodMk (ContinuousMap.measurable_eval cut)).prodMk measurable_const)
      exact (measurable_prefixPath hst.le).sub h
    have hsuf : Measurable suff := by
      have h : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => brownianBridgePath (s := (s : ℝ)) (t
        := (T : ℝ)) hst (p cut) y (ContinuousMap.const NNReal 0)) :=
        (continuous_brownianBridgePath_joint_provider hst).measurable.comp
          (((ContinuousMap.measurable_eval cut).prodMk measurable_const).prodMk measurable_const)
      exact measurable_bridgeSuffix.sub h
    exact hpre.prodMk ((ContinuousMap.measurable_eval cut).prodMk hsuf)
  -- Each split chord moves by at most the displacement of the split height.
  have hsub : F ⁻¹' (A ×ˢ (B ×ˢ C)) ⊆ {p | ‖prefixPath hst.le p - brownianBridgePath hs x m
    (ContinuousMap.const NNReal 0)‖ < ρ ∧ ‖bridgeSuffix (c := s) p - brownianBridgePath (s := (s :
    ℝ)) (t := (T : ℝ)) hst m y (ContinuousMap.const NNReal 0)‖ < ρ} := by
    intro p hp
    have hz : |p cut - m| < ρ / 2 := by
      have h := hp.2.1
      exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ⟨chord_compare hs x (p cut) m ρ hρ _ hp.1 hz,
      chord_compare_left hst y (p cut) m ρ hρ _ hp.2.2 hz⟩
  have hzero {a b : ℝ} (hab : a < b) : brownianBridgePath hab 0 0 (ContinuousMap.const NNReal 0) = 0
    := by
    ext u
    change (0 : ℝ) - ((u : ℝ) - a) / (b - a) * 0 + 0 + ((u : ℝ) - a) / (b - a) * (0 - 0) = 0
    ring
  have hstR : (s : ℝ) < (T : ℝ) := hst
  -- Both durations are at most U; use the zero-endpoint tube bounds.
  have hpref := htube hs (show (s : ℝ) - 0 ≤ U by linarith [show (s : ℝ) < T from hst]) 0 0
  have hsuff := htube (a := (s : ℝ)) (b := (T : ℝ)) hstR (show (T : ℝ) - s ≤ U by linarith
    [s.coe_nonneg]) 0 0
  simp only [hzero hs, sub_zero] at hpref
  simp only [hzero hstR, sub_zero] at hsuff
  have hvpos : 0 ≤ (s : ℝ) * ((T : ℝ) - s) / (T : ℝ) := le_trans hvmin.le hvlo
  have hg := hgauss (x + (s : ℝ) / T * (y - x)) m
    (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ)))
    (by simpa [Real.toNNReal_of_nonneg hvpos] using hvlo)
    (by simpa [Real.toNNReal_of_nonneg hvpos] using hvhi) hm
  -- Transfer the product rectangle through the exact joint split law.
  have hlaw := ch_brownian_bridge_split_joint_law hT hs hst x y
  have hmass : q₁ * (q₂ * q₁) ≤ (brownianBridgeLaw hT x y standardWienerPathLaw : Measure C(Icc (0 :
    ℝ) (T : ℝ), ℝ)) (F ⁻¹' (A ×ˢ (B ×ˢ C))) := by
    rw [← Measure.map_apply hmF (hA.prod (measurableSet_Ioo.prod hC))]
    rw [hlaw, Measure.prod_prod, Measure.prod_prod]
    apply mul_le_mul' _ (mul_le_mul' hg _)
    · simpa [A, hzero] using hpref
    · change q₁ ≤ (brownianBridgeLaw (s := (s : ℝ)) (t := (T : ℝ)) hst 0 0 standardWienerPathLaw :
      Measure C(Icc (s : ℝ) (T : ℝ), ℝ)) C
      exact hsuff
  exact hmass.trans (measure_mono hsub)
end PathLaws.DL
