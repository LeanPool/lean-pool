/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Overlap
public import LeanPool.CarberyRectangle.Lower

/-! # Reapplying the overlap inequality horizontally

Transposing the axes of the first overlap allows the same vertical - section
formula to count horizontal displacements. Such a displacement `h` can occur
only up to `A / t`, and the remaining vertical extent is at most `A / h`.
-/

public section
namespace Carbery.Overlap
open Set MeasureTheory Real
open scoped Interval

private theorem cap_transposed {S : Set (ℝ × ℝ)} {A : ℝ} (hS : cap S A) :
    cap (Prod.swap ⁻¹' S) A := by
  intro x x' y y' h
  have hc : {(y, x), (y', x), (y', x'), (y, x')} ⊆ S := by
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h (show (x, y) ∈ _ by simp)
    · exact h (show (x, y') ∈ _ by simp)
    · exact h (show (x', y') ∈ _ by simp)
    · exact h (show (x', y) ∈ _ by simp)
  simpa only [mul_comm] using hS y y' x x' hc

/-- The second-moment bound for the overlap itself, with the exact cutoff `A/t`. -/
theorem second {E : Set (ℝ × ℝ)} {A t : ℝ} (hE : MeasurableSet E) (hs : E ⊆ square)
    (hA : 0 < A) (hc : cap E A) (ht : 0 < t) :
    (beta E t) ^ 2 ≤ 2 * ∫ h in 0..A / t, min (beta E t) (A / h) := by
  let S := Prod.swap ⁻¹' B E t
  have hm : MeasurableSet S := measurable_swap (meas_B hE t)
  have hsS : S ⊆ square := fun p hp ↦ ⟨(hs hp.1).2, (hs hp.1).1⟩
  have hcS : cap S A := cap_transposed (fun x x' y y' h ↦ hc _ _ _ _ (fun p hp ↦ (h hp).1))
  have hmass : volume.real S = beta E t := by
    have hpres : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
      rw [Measure.volume_eq_prod ℝ ℝ]; exact Measure.measurePreserving_swap
    exact congrArg ENNReal.toReal (hpres.measure_preimage (meas_B hE t).nullMeasurableSet)
  have hzero (h : ℝ) (hv : A / t < h) : beta S h = 0 := by
    have hh := (div_pos hA ht).trans hv
    have he : B S h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨y, x⟩ ⟨hx, hx'⟩
      have hd := horizontal_dist hc ht (show (x, y) ∈ B E t from hx)
        (show (x + h, y) ∈ B E t from hx')
      rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hh] at hd
      exact hv.not_ge hd
    simp [beta, he]
  have hpos := div_pos hA ht
  have hcut : (∫ h in 0..1, beta S h) ≤ ∫ h in 0..A / t, beta S h := by
    rcases le_total 1 (A / t) with h | h
    · exact intervalIntegral.integral_mono_interval le_rfl zero_le_one h
        (ae_of_all _ fun x ↦ nonneg S x) (integrable_beta hm hsS _ _)
    · have hz : (∫ h in A / t..1, beta S h) = 0 := by
        apply intervalIntegral.integral_zero_ae
        rw [uIoc_of_le h]
        exact ae_of_all _ fun x hx ↦ hzero x hx.1
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (integrable_beta hm hsS 0 (A / t)) (integrable_beta hm hsS (A / t) 1)
      linarith
  have hdom : (∫ h in 0..A / t, beta S h) ≤ ∫ h in 0..A / t, min (beta E t) (A / h) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hpos.le (integrable_beta hm hsS _ _)
      (Lower.min_int hA.le (nonneg E t) hpos.le)
    intro h hh
    exact le_min ((beta_le hsS h).trans_eq hmass) (pointwise hm hsS hA.le hcS hh.1)
  have hf := first hm hsS
  rw [hmass] at hf
  linarith

end Carbery.Overlap
