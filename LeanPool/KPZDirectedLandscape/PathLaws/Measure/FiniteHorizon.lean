/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P16Ito.FiniteHorizonCompactIccSpace

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Lebesgue measure on a finite nonnegative time horizon

Compactness and deterministic interval transport shared by the stochastic
calculus of [BI-3.4a] and the occupation estimates of [BI-4.2].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The actual finite nonnegative time horizon is compact; used in [BI-3.4a]. -/
instance finiteHorizon_compactSpace (T : ℝ≥0) : CompactSpace (Set.Iic T) := by
  have heq : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by
    ext x
    simp only [Set.mem_Icc, Set.mem_Iic, zero_le, true_and]
  apply isCompact_iff_compactSpace.1
  rw [← heq]
  exact isCompact_Icc

/-- A finite nonnegative horizon contains its initial time; [BI-3.4a]. -/
instance finiteHorizon_nonempty (T : ℝ≥0) : Nonempty (Set.Iic T) := ⟨⟨0, T.val_nonneg⟩⟩

/-- The finite time measure is precisely Lebesgue measure on `[0,T]`.
This identifies the time convention in the occupation integrals of [BI-4.2]. -/
theorem OccupationExponential.map_occupationTimeMeasure (T : ℝ≥0) :
    (occupationTimeMeasure T).map (fun u : Iic T => (u.val : ℝ)) =
      (volume : Measure ℝ).restrict (Icc 0 (T : ℝ)) := by
  let f := fun u : Iic T => (u.val : ℝ)
  -- Embed the time carrier in the real interval.
  have hf : MeasurableEmbedding f :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hr : Set.range f = Icc 0 (T : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val.val_nonneg, u.property⟩
    · intro hx
      exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩
  -- Transport the pullback measure along the same embedding.
  exact (hf.map_comap volume).trans (congrArg (Measure.restrict volume) hr)

/-- Lebesgue time on a finite horizon has finite mass, as used in
[BI-3.4a] and [BI-4.2]. -/
instance (T : ℝ≥0) : IsFiniteMeasure (occupationTimeMeasure T) := by
  constructor
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ)
    (OccupationExponential.map_occupationTimeMeasure T)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ] at h
  have ht : (volume : Measure ℝ).restrict (Icc 0 (T : ℝ)) Set.univ < ⊤ := by
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      (measure_Icc_lt_top : volume (Icc 0 (T : ℝ)) < ⊤)
  simpa only [Set.preimage_univ] using h ▸ ht

/-- Single time points have zero Lebesgue mass on the finite horizon;
[BI-3.4a] and [BI-4.2]. -/
instance (T : ℝ≥0) : NullSingletonClass (occupationTimeMeasure T) := by
  constructor
  intro u
  apply le_antisymm _ bot_le
  refine (Measure.comap_apply_le (fun v : Iic T => (v.val : ℝ)) volume
    (measurableSet_singleton u).nullMeasurableSet).trans ?_
  simp

/-- The finite-horizon time measure gives an ordered interval its ordinary
Lebesgue length, including the zero-horizon case; [BI-3.4a]. -/
theorem occupationTimeMeasure_Ioc_provider {T : ℝ≥0} (s u : Set.Iic T) (hsu : s ≤ u) :
    occupationTimeMeasure T (Set.Ioc s u) =
      ENNReal.ofReal ((u.val : ℝ) - (s.val : ℝ)) := by
  let f := fun v : Set.Iic T => (v.val : ℝ)
  have hf : MeasurableEmbedding f :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  -- The time carrier embeds its ordered interval as the real interval.
  have himage : f '' Set.Ioc s u = Set.Ioc (s.val : ℝ) (u.val : ℝ) := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.1, hv.2⟩
    · intro hr
      have hr0 : 0 ≤ r := s.val.val_nonneg.trans hr.1.le
      have hrT : (⟨r, hr0⟩ : ℝ≥0) ≤ T := hr.2.trans u.property
      exact ⟨⟨⟨r, hr0⟩, hrT⟩, ⟨hr.1, hr.2⟩, rfl⟩
  -- Pull back Lebesgue measure and compute the nonnegative interval length.
  have hlength : ((u.val - s.val : ℝ≥0) : ℝ) = (u.val : ℝ) - (s.val : ℝ) :=
    NNReal.coe_sub hsu
  calc
    _ = ENNReal.ofReal ((u.val - s.val : ℝ≥0) : ℝ) := by
      change volume.comap f (Set.Ioc s u) = _
      rw [Measure.comap_apply f hf.injective (fun _ hs => hf.measurableSet_image.mpr hs)
        volume measurableSet_Ioc, himage, Real.volume_Ioc, hlength]
    _ = _ := congrArg ENNReal.ofReal hlength

namespace OccupationExponential

/-- Translate the actual time domain of a block into the original
Brownian horizon, as used in [BI-4.2]. -/
def intervalTime {T : ℝ≥0} (s t : Iic T) (hst : s ≤ t)
    (u : Iic (t.val - s.val)) : Iic T :=
  ⟨s.val + u.val,
    ((add_le_add (le_refl s.val) u.property).trans_eq
      (add_tsub_cancel_of_le (show s.val ≤ t.val from hst))).trans t.property⟩

/-- Translation identifies the time measure on a block with restricted
Lebesgue time in the original horizon. This is the time split in [BI-4.2]. -/
theorem map_time_interval {T : ℝ≥0} (s t : Iic T) (hst : s ≤ t) :
    (occupationTimeMeasure (t.val - s.val)).map (intervalTime s t hst) =
      (occupationTimeMeasure T).restrict (Icc s t) := by
  have hc : Continuous (intervalTime s t hst) :=
    (continuous_const.add continuous_subtypeVal).subtype_mk _
  have hi : Function.Injective (intervalTime s t hst) := by
    intro u v huv
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val huv))
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  have hcoe (R : ℝ≥0) : MeasurableEmbedding (fun u : Iic R => (u.val : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hadd : MeasurableEmbedding (fun x : ℝ => (s.val : ℝ) + x) :=
    (Homeomorph.addLeft (s.val : ℝ)).measurableEmbedding
  have hcomp : (fun u : Iic (t.val - s.val) => ((intervalTime s t hst u).val : ℝ)) =
      (fun u : Iic (t.val - s.val) => (s.val : ℝ) + (u.val : ℝ)) := by
    funext u
    exact NNReal.coe_add _ _
  have hcomap : (occupationTimeMeasure T).comap (intervalTime s t hst) =
      occupationTimeMeasure (t.val - s.val) := by
    unfold occupationTimeMeasure
    rw [Measure.comap_comap he.measurableSet_image' (hcoe T).injective
      (hcoe T).measurableSet_image' (volume : Measure ℝ)]
    change (volume : Measure ℝ).comap (fun u => ((intervalTime s t hst u).val : ℝ)) = _
    rw [hcomp]
    have h := Measure.comap_comap (hcoe (t.val - s.val)).measurableSet_image' hadd.injective
      hadd.measurableSet_image' (volume : Measure ℝ)
    change ((volume : Measure ℝ).comap (fun x : ℝ => (s.val : ℝ) + x)).comap
      (fun u : Iic (t.val - s.val) => (u.val : ℝ)) =
        (volume : Measure ℝ).comap (fun u : Iic (t.val - s.val) => (s.val : ℝ) + (u.val : ℝ)) at h
    rw [← h]
    have hp := hadd.comap_map (volume : Measure ℝ)
    rw [(measurePreserving_add_left (volume : Measure ℝ) (s.val : ℝ)).map_eq] at hp
    rw [hp]
  have hr : Set.range (intervalTime s t hst) = Icc s t := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨le_add_of_nonneg_right u.val.val_nonneg,
        (add_le_add (le_refl s.val) u.property).trans_eq
          (add_tsub_cancel_of_le (show s.val ≤ t.val from hst))⟩
    · intro hx
      refine ⟨⟨x.val - s.val, tsub_le_tsub_right (show x.val ≤ t.val from hx.2) s.val⟩, ?_⟩
      exact Subtype.ext (add_tsub_cancel_of_le (show s.val ≤ x.val from hx.1))
  calc
    _ = ((occupationTimeMeasure T).comap (intervalTime s t hst)).map (intervalTime s t hst) := by
      rw [hcomap]
    _ = _ := (he.map_comap (occupationTimeMeasure T)).trans
      (congrArg ((occupationTimeMeasure T).restrict) hr)

/-- Inclusion of a shorter initial interval into the Brownian horizon,
used for the past weight in [BI-4.2]. -/
def prefixTime {T : ℝ≥0} (s : Iic T) (u : Iic s.val) : Iic T :=
  ⟨u.val, u.property.trans s.property⟩

/-- The initial-interval time measure is the restriction of the original
time measure. This is the initial part of each split in [BI-4.2]. -/
theorem map_time_prefix {T : ℝ≥0} (s : Iic T) :
    (occupationTimeMeasure s.val).map (prefixTime s) =
      (occupationTimeMeasure T).restrict (Iic s) := by
  have hc : Continuous (prefixTime s) := continuous_subtypeVal.subtype_mk _
  have hi : Function.Injective (prefixTime s) := fun u v h => Subtype.ext (congrArg (fun w : Iic T
    => w.val) h)
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  have hcoe : MeasurableEmbedding (fun u : Iic T => (u.val : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hcomap : (occupationTimeMeasure T).comap (prefixTime s) = occupationTimeMeasure s.val := by
    unfold occupationTimeMeasure
    exact Measure.comap_comap he.measurableSet_image' hcoe.injective hcoe.measurableSet_image'
      volume
  have hr : Set.range (prefixTime s) = Iic s := by
    ext x
    exact ⟨fun ⟨u, h⟩ => h ▸ u.property, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  calc
    _ = ((occupationTimeMeasure T).comap (prefixTime s)).map (prefixTime s) := by rw [hcomap]
    _ = _ := (he.map_comap _).trans (congrArg ((occupationTimeMeasure T).restrict) hr)

end OccupationExponential

end PathLaws

end
