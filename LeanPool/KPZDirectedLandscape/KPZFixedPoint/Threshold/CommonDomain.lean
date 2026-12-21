/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Threshold cutoffs on a common lower domain

The two cutoffs in equation (4.7) of the Acta edition of MQR restrict the
order-wise integrals in (A.1)
to the product of strict upper half-lines.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

/-- The strict cutoff at the height belonging to a point's tag. -/
noncomputable def taggedThresholdWeight {m : ℕ} (b : Fin m → ℝ)
    (x : Fin m × ℝ) : ℝ :=
  (thresholdSet b).indicator (fun _ => 1) x

/-- Apply the tagged cutoff to both arguments of the kernel. -/
noncomputable def taggedThresholdKernel {m : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (x y : Fin m × ℝ) : ℝ :=
  taggedThresholdWeight b x * taggedThresholdWeight b y * K x y

private theorem threshold_tuple_restrict {m : ℕ} {a b : Fin m → ℝ}
    (hab : a ≤ b) (k : ℕ) :
    (tupleMeasure (fredholmMeasure a) k).restrict (univ.pi fun _ => thresholdSet b) =
      fredholmMinorMeasure b k := by
  have hsub : thresholdSet b ⊆ thresholdSet a := fun x hx => (hab x.1).trans_lt hx
  let : SigmaFinite (fredholmMeasure a) := sigmaFinite_fredholmMeasure a
  unfold tupleMeasure fredholmMinorMeasure
  rw [Measure.restrict_pi_pi]
  change (Measure.pi fun _ : Fin k =>
    ((Measure.count.prod volume).restrict (thresholdSet a)).restrict (thresholdSet b)) =
      Measure.pi fun _ : Fin k => (Measure.count.prod volume).restrict (thresholdSet b)
  simp only [Measure.restrict_restrict_of_subset hsub]

private theorem threshold_cutoff_minor {m k : ℕ} (b : Fin m → ℝ)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (z : Fin k → Fin m × ℝ) :
    minor (taggedThresholdKernel b K) z =
      (univ.pi fun _ => thresholdSet b).indicator (minor K) z := by
  classical
  by_cases hz : ∀ i, z i ∈ thresholdSet b
  · rw [indicator_of_mem (mem_univ_pi.mpr hz)]
    refine congrArg Matrix.det ?_
    ext i j
    simp only [Matrix.of_apply, taggedThresholdKernel, taggedThresholdWeight,
      indicator_of_mem (hz i), indicator_of_mem (hz j), one_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    rw [indicator_of_notMem (fun hz' => hz (mem_univ_pi.mp hz'))]
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.of_apply, taggedThresholdKernel, taggedThresholdWeight,
      indicator_of_notMem hi, zero_mul]

/-- Integrating the cut minor on the lower domain gives the upper-domain integral. -/
theorem integral_taggedThresholdKernel_minor {m k : ℕ} {a b : Fin m → ℝ} (hab : a ≤ b)
    (K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) :
    (∫ z, minor (taggedThresholdKernel b K) z ∂tupleMeasure (fredholmMeasure a) k) =
      ∫ z, minor K z ∂fredholmMinorMeasure b k := by
  simp_rw [threshold_cutoff_minor]
  rw [integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_thresholdSet b),
    threshold_tuple_restrict hab]

/-- Cutting a kernel preserves its admissibility on the fixed domain. -/
theorem isAdmissible_taggedThresholdKernel {m : ℕ} {a : Fin m → ℝ}
    [SigmaFinite (fredholmMeasure a)] (b : Fin m → ℝ)
    {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ} (hK : IsAdmissible (fredholmMeasure a) K) :
    IsAdmissible (fredholmMeasure a) (taggedThresholdKernel b K) := by
  have hs (k : ℕ) : MeasurableSet (univ.pi (fun _ : Fin k => thresholdSet b)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_thresholdSet b
  constructor
  · intro k
    have hminor : minor (k := k) (taggedThresholdKernel b K) =
        (univ.pi fun _ => thresholdSet b).indicator (minor K) :=
      funext (threshold_cutoff_minor b K)
    rw [hminor]
    exact (hK.integrable_minor k).indicator (hs k)
  · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hK.summable_abs_integrals
    · exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg k.factorial)
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k.factorial)
      simp_rw [threshold_cutoff_minor, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hs k)]
      exact integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => norm_nonneg _) (hK.integrable_minor k).norm

end KPZDirectedLandscape.KPZFixedPoint
