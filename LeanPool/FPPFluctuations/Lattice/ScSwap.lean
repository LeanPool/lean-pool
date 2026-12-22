/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScSwap.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Tactic.Ring

/-!
# Envelope comparison at reciprocal slopes

The termwise comparison of the amplitude-dependent scales passes to the
supremum defining the envelope in Lemma `swap` of `scales.tex`.
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- Reflection in the horizontal axis preserves the scale envelope. -/
theorem scSwap_envelopeB_neg (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (ρ A s t : ℝ) :
    envelopeB μ ρ A s (-t) = envelopeB μ ρ A s t := by
  unfold envelopeB
  simp_rw [scSwap_scaleRA_neg μ hrefl]

private theorem scSwap_envelopeB_le (μ : PtNorm 1) {ρ A s t t' C : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hcompare : ∀ m : ℝ, 1 ≤ m → scaleRA μ A m t ≤ C * scaleRA μ A m t') :
    envelopeB μ ρ A s t ≤ C * envelopeB μ ρ A s t' := by
  apply envelopeB_le_of_forall μ hs t
  intro m hm hms
  have hw : 0 ≤ (s / m) ^ ρ :=
    Real.rpow_nonneg (div_nonneg (zero_le_one.trans hs) (zero_le_one.trans hm)) _
  calc
    (s / m) ^ ρ * scaleRA μ A m t ≤ (s / m) ^ ρ * (C * scaleRA μ A m t') :=
      mul_le_mul_of_nonneg_left (hcompare m hm) hw
    _ = C * ((s / m) ^ ρ * scaleRA μ A m t') := by ring
    _ ≤ C * envelopeB μ ρ A s t' :=
      mul_le_mul_of_nonneg_left (le_envelopeB μ hρ hA hm hms t') hC

/-- The envelope comparison is uniform in amplitude and length. -/
theorem envelopeB_swap (μ : PtNorm 1) (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 4 → ∀ A s : ℝ, 0 < A → 1 ≤ s →
      envelopeB μ ρ A s t ≤ C * envelopeB μ ρ A s (1 / |t|) ∧
        envelopeB μ ρ A s (1 / |t|) ≤ C * envelopeB μ ρ A s t := by
  obtain ⟨C, hC, hcompare⟩ := scaleRA_swap μ hswap hrefl hS
  have hC₀ := zero_le_one.trans hC
  refine ⟨C, hC, fun t ht ht' A s hA hs => ⟨?_, ?_⟩⟩
  · exact scSwap_envelopeB_le μ hρ hA hs hC₀
      (fun m hm => (hcompare t ht ht' A m hA (zero_lt_one.trans_le hm)).1)
  · exact scSwap_envelopeB_le μ hρ hA hs hC₀
      (fun m hm => (hcompare t ht ht' A m hA (zero_lt_one.trans_le hm)).2)

end FPPLattice
