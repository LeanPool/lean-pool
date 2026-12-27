/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Basic

/-! # Blackbody interface: obstructions and kill
criteria

Obstructions proved, not hidden: a single flux
readout cannot return width or temperature, a
single peak readout cannot return width or
temperature, and the cross-readout invariant alone
cannot return width, because equal readouts hide
different splits. Kill criteria are exact: flux
ratio, peak ratio, cross invariant, ordering, and
half-width values. Mismatch kills, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: concrete pairs in obstruction
proofs are witnesses inside the relations, not
physical values. Greg D. Partin's C19 foundation
is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source.
-/

namespace LeanPool.BlackbodyInterface

public section

theorem flux_witness_wide :
    flux 1 2 1 1 = 1 := by
  unfold flux effTemp soften quartic
  grind

theorem flux_witness_sharp :
    flux 1 1 1 0 = 1 := by
  unfold flux effTemp soften quartic
  grind

theorem no_function_flux_width :
    ¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
      f (flux a T H sigma) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 2 1 1
  have h2 := hf 1 1 1 0
  rw [flux_witness_wide] at h1
  rw [flux_witness_sharp] at h2
  grind

theorem no_function_flux_temp :
    ¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
      f (flux a T H sigma) = T := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 2 1 1
  have h2 := hf 1 1 1 0
  rw [flux_witness_wide] at h1
  rw [flux_witness_sharp] at h2
  grind

theorem peak_witness_wide :
    peak 2 2 1 1 = 2 := by
  unfold peak effTemp soften
  grind

theorem peak_witness_sharp :
    peak 2 1 1 0 = 2 := by
  unfold peak effTemp soften
  grind

theorem no_function_peak_width :
    ¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
      f (peak b T H sigma) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 2 1 1
  have h2 := hf 2 1 1 0
  rw [peak_witness_wide] at h1
  rw [peak_witness_sharp] at h2
  grind

theorem no_function_peak_temp :
    ¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
      f (peak b T H sigma) = T := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 2 1 1
  have h2 := hf 2 1 1 0
  rw [peak_witness_wide] at h1
  rw [peak_witness_sharp] at h2
  grind

theorem invariant_witness_wide :
    flux 1 2 1 1 * quartic (peak 2 2 1 1) = 16 := by
  rw [flux_witness_wide, peak_witness_wide]
  unfold quartic
  grind

theorem invariant_witness_sharp :
    flux 1 1 1 0 * quartic (peak 2 1 1 0) = 16 := by
  rw [flux_witness_sharp, peak_witness_sharp]
  unfold quartic
  grind

theorem no_function_invariant_width :
    ¬ ∃ f : Rat -> Rat, ∀ a b T H sigma : Rat,
      f (flux a T H sigma
        * quartic (peak b T H sigma)) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 2 2 1 1
  have h2 := hf 1 2 1 1 0
  rw [invariant_witness_wide] at h1
  rw [invariant_witness_sharp] at h2
  grind

theorem equal_flux_hides_split :
    flux 1 2 1 1 = flux 1 1 1 0
      ∧ (2 : Rat) ≠ 1 ∧ (1 : Rat) ≠ 0 := by
  rw [flux_witness_wide, flux_witness_sharp]
  grind

theorem equal_peak_hides_split :
    peak 2 2 1 1 = peak 2 1 1 0
      ∧ (2 : Rat) ≠ 1 ∧ (1 : Rat) ≠ 0 := by
  rw [peak_witness_wide, peak_witness_sharp]
  grind

/-! ## Mains: Falsification -/

/-- Main: degeneracy_obstruction. -/
theorem degeneracy_obstruction :
    (¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
      f (flux a T H sigma) = sigma)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
        f (flux a T H sigma) = T)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
        f (peak b T H sigma) = sigma)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
        f (peak b T H sigma) = T)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ a b T H sigma : Rat,
        f (flux a T H sigma
          * quartic (peak b T H sigma)) = sigma) := by
  exact ⟨no_function_flux_width, no_function_flux_temp,
    no_function_peak_width, no_function_peak_temp,
    no_function_invariant_width⟩

/-- Main: falsification_kill_criteria. -/
theorem falsification_kill_criteria
    {a b T H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) :
    flux a T H sigma / sharpFlux a T
        = quartic (soften H sigma)
      ∧ peak b T H sigma
        = sharpPeak b T / soften H sigma
      ∧ flux a T H sigma
          * quartic (peak b T H sigma)
        = a * quartic b
      ∧ flux a T H sigma < sharpFlux a T
      ∧ sharpPeak b T < peak b T H sigma
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ peak b T H H = 2 * sharpPeak b T := by
  exact ⟨flux_div_sharp ha hT,
    peak_eq_sharp_div_soften hT hH (by grind),
    cross_invariant hT hH (by grind),
    flux_lt_sharp ha hT hH hs,
    peak_gt_sharp hb hT hH hs,
    flux_half hH,
    peak_half hT hH⟩

/-- Main: capstone_blackbody_interface. -/
theorem capstone_blackbody_interface
    {a b T H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) :
    flux a T H sigma * quartic (peak b T H sigma)
        = a * quartic b
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ sharpPeak b T < peak b T H sigma
      ∧ effTemp T H sigma < T := by
  exact ⟨cross_invariant hT hH (by grind),
    recoveredWidthFromPeak_eq hb hT hH (by grind),
    flux_lt_sharp ha hT hH hs,
    peak_gt_sharp hb hT hH hs,
    effTemp_lt_T hT hH hs⟩
