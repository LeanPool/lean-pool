/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorOffsetBoundAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.NetworkComparison
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeans
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonnegAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-! # Bounds for the raw reference trip and its mean -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The potential at cut `j` of the reference road of type `b`. -/
noncomputable def cutPotential (π : RoadPair P g n) (b : Bool) (j : ℤ) (x : World π.U Unit) : ℝ :=
  (occurrencePotential f.h n x.1 (copyWalk π (referenceCopy b) x)
    (copyCut π (referenceCopy b) x j)).toReal

/-- The nonnegative part of the path defect between cuts `-1` and `1`. -/
noncomputable def positiveDefect (π : RoadPair P g n) (b : Bool) (x : World π.U Unit) : ℝ≥0∞ :=
  ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π (referenceCopy b) x)
    (copyCut π (referenceCopy b) x (-1)) (copyCut π (referenceCopy b) x 1))

/-- Bound the trip by the road defect, its potential change, and the box deficit. -/
noncomputable def majorant (π : RoadPair P g n) (B : ℝ) (b : Bool) (x : World π.U Unit) : ℝ :=
  (positiveDefect π b x).toReal + cutPotential π b 1 x - cutPotential π b (-1) x +
    3 * (boxDeficit μ n B x.1).toReal

theorem measurable_positiveDefect (π : RoadPair P g n) (b : Bool) :
    Measurable (positiveDefect π b) := by
  have hR := copyMeasurable_walk π (referenceCopy b)
  have hc (t : ℝ) := Roads.measurable_cutParameter hR t
  have hp (t : ℝ) := copyMeasurable_occurrencePotential f.h n measurable_fst hR (hc t)
  exact (((copyMeasurable_forward f.h n measurable_fst hR (hc (-1)) (hc 1)).sub
    (hp 1)).add (hp (-1))).ennreal_ofReal

/-- A reference leg inside the window is controlled by the positive full defect and endpoint
potentials.
-/
theorem leg_majorant (π : RoadPair P g n) (B : ℝ) (b : Bool) (x : World π.U Unit)
    (hfinite : boxDeficit μ n B x.1 ≠ ∞)
    (hbox : ∀ u : ℝ, -1 ≤ (copyWalk π (referenceCopy b) x).val.2 u →
      (copyWalk π (referenceCopy b) x).val.2 u ≤ 1 →
      ∀ i : Fin 2, |walkPoint (copyWalk π (referenceCopy b) x) u i - (0 : Plane) i| ≤ B * (n : ℝ))
    (a b' : ℝ) (ha : -1 < (copyWalk π (referenceCopy b) x).val.2 a ∧
      (copyWalk π (referenceCopy b) x).val.2 a < 1)
    (hb : -1 < (copyWalk π (referenceCopy b) x).val.2 b' ∧
      (copyWalk π (referenceCopy b) x).val.2 b' < 1) :
    |signedExcess f.h n x.1 (copyWalk π (referenceCopy b) x) a b'| ≤ majorant π B b x := by
  let c := referenceCopy b
  let w := copyWalk π c x
  have hc (t : ℝ) : w.val.2 (copyCut π c x t) = t := Roads.clock_cutParameter w t
  have hmono := Roads.monotone_cutParameter w
  have hclock := w.property.2.1
  have hlo (u : ℝ) (hu : -1 < w.val.2 u) : copyCut π c x (-1) ≤ u :=
    (Roads.cutParameter_le_iff w (-1) u).mpr hu.le
  have hhi (u : ℝ) (hu : w.val.2 u < 1) : u ≤ copyCut π c x 1 := by
    by_contra hh
    have hh' := hclock (le_of_lt (lt_of_not_ge hh))
    rw [hc] at hh'
    exact (not_le_of_gt hu) hh'
  have hlower : ∀ u v, copyCut π c x (-1) ≤ u → u ≤ v → v ≤ copyCut π c x 1 →
      -(boxDeficit μ n B x.1).toReal ≤ forwardExcess f.h n x.1 w u v := by
    intro u v hlu huv hvr
    have hu1 := hclock hlu
    have hv2 := hclock hvr
    rw [hc] at hu1 hv2
    have hu2 := (hclock huv).trans hv2
    have hv1 := hu1.trans (hclock huv)
    have h := portionExcess_ge f n x.1 w u v huv 0 B (hbox u hu1 hu2) (hbox v hv1 hv2)
    change ENNReal.ofReal (-forwardExcess f.h n x.1 w u v) ≤ boxDeficit μ n B x.1 at h
    have := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp h
    linarith only [this]
  have hbound := signed_window_le f.h n x.1 w ENNReal.toReal_nonneg
    (le_min (hlo a ha.1) (hlo b' hb.1)) (max_le (hhi a ha.2) (hhi b' hb.2)) hlower
  have hpos : occurrenceDefect f.h n x.1 w (copyCut π c x (-1)) (copyCut π c x 1) ≤
      (positiveDefect π b x).toReal := by
    have hp (d : ℝ) : d ≤ (ENNReal.ofReal d).toReal := by
      by_cases hd : 0 ≤ d
      · rw [ENNReal.toReal_ofReal hd]
      · exact (le_of_not_ge hd).trans ENNReal.toReal_nonneg
    exact hp _
  unfold occurrenceDefect at hpos
  simp only [majorant, cutPotential, Int.cast_one, Int.cast_neg]
  linarith only [hbound, hpos]

section Inputs

variable (P : Measure Config) [IsProbabilityMeasure P]
  (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
  (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ)

include F hPF p hp hMoment hAtom hμ

/-- The endpoint potentials cancel in the mean of the majorant. -/
theorem majorant_mean {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (B M : ℝ)
    (hKint : Integrable (fun x : World π.U Unit => (boxDeficit μ n B x.1).toReal) (worldLaw P π.U
      Unit))
    (hKM : (∫ x : World π.U Unit, (boxDeficit μ n B x.1).toReal ∂(worldLaw P π.U Unit)) ≤ M)
    (b : Bool) :
    Integrable (majorant π B b) (worldLaw P π.U Unit) ∧
      (∫ x, majorant π B b x ∂(worldLaw P π.U Unit)) ≤ 2 * (π.value - 1) + 3 * M := by
  have ha := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy b) (-1)
  have hb := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy b) 1
  have hcov := coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy b) (-1) 1
    (by norm_num)
  have hD : ∫⁻ x, positiveDefect π b x ∂(worldLaw P π.U Unit) ≤ ENNReal.ofReal (2 * (π.value - 1))
    := by
    refine (lintegral_mono fun x => ?_).trans (by simpa using hcov)
    have hcut := Roads.monotone_cutParameter (copyWalk π (referenceCopy b) x) (show (-1 : ℝ) ≤
      1 by norm_num)
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le ⟨le_rfl, hcut, le_rfl⟩ le_rfl))
  have hv : 0 ≤ 2 * (π.value - 1) := by
    have hA := PeriodMeanNonnegAux.main P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have hmax := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    unfold RoadPair.value
    linarith only [hA, hmax]
  obtain ⟨hDi, _, hDM⟩ := real_mean_bound (measurable_positiveDefect π b) hv hD
  change Integrable (cutPotential π b (-1)) _ ∧ _ at ha
  change Integrable (cutPotential π b 1) _ ∧ _ at hb
  have haeq : (∫ x, cutPotential π b (-1) x ∂(worldLaw P π.U Unit)) = anchorMean π b := ha.2
  have hbeq : (∫ x, cutPotential π b 1 x ∂(worldLaw P π.U Unit)) = anchorMean π b := hb.2
  have hRi := ((hDi.fun_add hb.1).sub' ha.1).fun_add (hKint.const_mul 3)
  refine ⟨hRi, ?_⟩
  change (∫ x, ((positiveDefect π b x).toReal + cutPotential π b 1 x - cutPotential π b (-1) x) +
    3 * (boxDeficit μ n B x.1).toReal ∂(worldLaw P π.U Unit)) ≤ _
  rw [integral_add ((hDi.fun_add hb.1).sub' ha.1) (hKint.const_mul 3),
    integral_sub (hDi.fun_add hb.1) ha.1, integral_add hDi hb.1, integral_const_mul,
    haeq, hbeq]
  linarith only [hDM, hKM]

end Inputs
end AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux
