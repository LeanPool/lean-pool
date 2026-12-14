/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import Mathlib.MeasureTheory.Measure.Prod

/-! Counting endpoint centers by integrating their configuration-dependent lag bands. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corErase_lintegral_measure_le {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ} {h : ℝ} {p : Vertex 1}
    (hband : ∀ᵐ ω ∂P, ∃ u v : ℝ, ∀ c : ℝ,
      corContact k N S T G H f h c ω p → |u - v - c| ≤ 3 * h)
    {A : Set (Config 1)} (hA : MeasurableSet A) :
    (∫⁻ c : ℝ, P {ω | corContact k N S T G H f h c ω p ∧ ω ∈ A}) ≤
      ENNReal.ofReal (6 * h) * P A := by
  let E := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧ z.2 ∈ A}
  have hE : MeasurableSet E :=
    (measurable_prodMk_left (measurableSet_corContact k N S T G H f p)).inter
      (measurable_snd hA)
  calc
    _ = (volume.prod P) E := (Measure.prod_apply hE).symm
    _ = ∫⁻ ω, volume {c : ℝ | corContact k N S T G H f h c ω p ∧ ω ∈ A} ∂P :=
      Measure.prod_apply_symm hE
    _ ≤ ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal (6 * h)) ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hband] with ω hω
      by_cases hw : ω ∈ A
      · obtain ⟨u, v, huv⟩ := hω
        rw [Set.indicator_of_mem hw]
        refine (measure_mono (t := Icc (u - v - 3 * h) (u - v + 3 * h)) ?_).trans ?_
        · intro c hc
          obtain ⟨hl, hr⟩ := abs_le.mp (huv c hc.1)
          exact ⟨by linarith only [hr], by linarith only [hl]⟩
        · rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [Set.indicator_of_notMem hw, show {c : ℝ |
          corContact k N S T G H f h c ω p ∧ ω ∈ A} = ∅ by simp [hw], measure_empty]
    _ = _ := lintegral_indicator_const hA _

end FPPLattice
