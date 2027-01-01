/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
public import Mathlib.Analysis.Convex.Topology

/-! # Continuous occurrence observables and rational window suprema -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux

/-- A closed monotone-clock window of positive width is the closure of its rational points.
This includes the entire pauses at either endpoint. -/
theorem window_subset_closure_rationals (R : ParametrizedWalk) {lo hi : ℝ} (h : lo < hi) :
    R.val.2 ⁻¹' Icc lo hi ⊆ closure ((Set.range fun q : ℚ => (q : ℝ)) ∩
      (R.val.2 ⁻¹' Icc lo hi)) := by
  let W := R.val.2 ⁻¹' Icc lo hi
  have hc : Convex ℝ W :=
    (ordConnected_preimage (show ℝ →o ℝ from ⟨R.val.2, R.property.2.1⟩)).convex
  have hn : (interior W).Nonempty := by
    obtain ⟨t, ht⟩ := exists_between h
    obtain ⟨u, hu⟩ := Roads.clock_surjective R t
    have hu' : u ∈ R.val.2 ⁻¹' Ioo lo hi := by
      change lo < R.val.2 u ∧ R.val.2 u < hi
      rw [hu]
      exact ht
    have ho := R.val.2.continuous.isOpen_preimage (Ioo lo hi) isOpen_Ioo
    exact ⟨u, interior_mono (preimage_mono Ioo_subset_Icc_self)
      (ho.interior_eq.symm ▸ hu')⟩
  have hd : interior W ⊆ closure ((Set.range fun q : ℚ => (q : ℝ)) ∩ W) := by
    intro u hu
    apply mem_closure_iff.mpr
    intro O hO huO
    obtain ⟨v, hv, hvQ⟩ := Rat.denseRange_cast.inter_open_nonempty
      (O ∩ interior W) (hO.inter isOpen_interior) ⟨u, huO, hu⟩
    exact ⟨v, hv.1, hvQ, interior_subset hv.2⟩
  exact subset_closure.trans ((hc.closure_interior_eq_closure_of_nonempty_interior
  hn).symm.subset.trans
    (closure_minimal hd isClosed_closure))

/-- Countable reduction for a continuous nonnegative observable in a clock window. -/
theorem window_iSup_eq_rat (R : ParametrizedWalk) {lo hi : ℝ} (h : lo < hi)
    (F : ℝ → ℝ≥0∞) (hF : Continuous F) :
    (⨆ u ∈ R.val.2 ⁻¹' Icc lo hi, F u) =
      ⨆ q : ℚ, ⨆ (_ : R.val.2 (q : ℝ) ∈ Icc lo hi), F q := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    have hclosed : IsClosed {v | F v ≤ ⨆ q : ℚ, ⨆ (_ : R.val.2 (q : ℝ) ∈ Icc lo hi), F q} :=
      isClosed_le hF continuous_const
    apply closure_minimal (t := {v | F v ≤ ⨆ q : ℚ, ⨆ (_ : R.val.2 (q : ℝ) ∈ Icc lo hi), F q})
      ?_ hclosed (window_subset_closure_rationals R h hu)
    rintro v ⟨⟨q, rfl⟩, hv⟩
    change F (q : ℝ) ≤ ⨆ r : ℚ, ⨆ (_ : R.val.2 (r : ℝ) ∈ Icc lo hi), F r
    exact le_iSup₂_of_le q hv le_rfl
  · exact iSup₂_le fun q hq => le_iSup_of_le (q : ℝ) (le_iSup_of_le hq le_rfl)

/-- The same reduction in both endpoints of a signed interval. -/
theorem window_iSup₂_eq_rat (R : ParametrizedWalk) {lo hi : ℝ} (h : lo < hi)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Continuous (fun uv : ℝ × ℝ => F uv.1 uv.2)) :
    (⨆ u ∈ R.val.2 ⁻¹' Icc lo hi, ⨆ v ∈ R.val.2 ⁻¹' Icc lo hi, F u v) =
      ⨆ q : ℚ, ⨆ (_ : R.val.2 (q : ℝ) ∈ Icc lo hi),
        ⨆ r : ℚ, ⨆ (_ : R.val.2 (r : ℝ) ∈ Icc lo hi), F q r := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    rw [window_iSup_eq_rat R h (F u) (hF.comp (continuous_const.prodMk continuous_id))]
    refine iSup₂_le fun r hr => ?_
    have hb : F u r ≤ ⨆ v ∈ R.val.2 ⁻¹' Icc lo hi, F v r :=
      le_iSup₂_of_le u hu le_rfl
    rw [window_iSup_eq_rat R h (fun v => F v r)
      (hF.comp (continuous_id.prodMk continuous_const))] at hb
    exact hb.trans (iSup₂_le fun q hq => le_iSup₂_of_le q hq
      (le_iSup₂_of_le r hr le_rfl))
  · exact iSup₂_le fun q hq => iSup₂_le fun r hr =>
      le_iSup₂_of_le (q : ℝ) hq (le_iSup₂_of_le (r : ℝ) hr le_rfl)

/-- Forward excess is the increment of the continuous signed primitive. -/
theorem forward_eq_raw (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config)
    (R : ParametrizedWalk) {u v : ℝ} (huv : u ≤ v) :
    forwardExcess h n ω R u v =
      R415.P2.rawOccurrenceCost ((tilt n) • h) ω R u v := by
  rw [R415.P2.rawOccurrenceCost_eq _ _ _ huv]
  rfl

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The core gauge agrees with the continuous occurrence interpolation. -/
theorem gauge_eq_interpolated (π : RoadPair P g n) (c : RoadCopy Λ)
    (x : World π.U Λ) (u : ℝ) :
    gaugeAt π c x u = R415.P2.interpolatedGauge ((tilt n) • f.h) x.1
      (copyWalk π c x) (markedGauge π c x) u := by
  have hm := Roads.monotone_cutParameter (copyWalk π c x)
  have hu : copyCut π c x (⌊(copyWalk π c x).val.2 u⌋ : ℤ) ≤ u :=
    (Roads.cutParameter_le_iff _ _ _).mpr (Int.floor_le _)
  unfold gaugeAt R415.P2.interpolatedGauge R415.P2.gaugeInPeriod
  dsimp only
  rw [forward_eq_raw _ _ _ _ hu]
  congr 1
  unfold periodSlope copyForward R415.P2.correctedPeriod
  simp only [copyCut, Nat.cast_one]
  rw [forward_eq_raw _ _ _ _ (hm (by linarith))]

theorem continuous_gauge (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Continuous (gaugeAt π c x) := by
  change Continuous (fun u => gaugeAt π c x u)
  simp_rw [gauge_eq_interpolated]
  exact R415.P2.continuous_interpolatedGauge _ _ _ _

/-- Signed costs are increments of one continuous primitive in either order. -/
theorem signed_eq_raw (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config)
    (R : ParametrizedWalk) (u v : ℝ) :
    signedExcess h n ω R u v = R415.P2.rawOccurrenceCost ((tilt n) • h) ω R u v := by
  unfold signedExcess
  split_ifs with huv
  · exact forward_eq_raw _ _ _ _ huv
  · rw [forward_eq_raw _ _ _ _ (le_of_not_ge huv)]
    unfold R415.P2.rawOccurrenceCost
    ring

theorem continuous_raw (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (R : ParametrizedWalk) :
    Continuous (fun uv : ℝ × ℝ => signedExcess h n ω R uv.1 uv.2) := by
  have hp : Continuous (R415.P2.signedOccurrencePrimitive ((tilt n) • h) ω R) := by
    change Continuous (fun u => R415.P2.signedOccurrencePrimitive ((tilt n) • h) ω R u)
    simp_rw [R415.P2.signedOccurrencePrimitive_eq_interpolateSequence]
    exact Roads.continuous_interpolateSequence _
  simp_rw [signed_eq_raw, R415.P2.rawOccurrenceCost]
  exact (hp.comp continuous_snd).sub (hp.comp continuous_fst)

end AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux
