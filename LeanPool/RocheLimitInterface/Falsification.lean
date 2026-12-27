/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Basic
public import LeanPool.RocheLimitInterface.Interval

/-! # Roche limit interface: obstructions and kill criteria

A single cubed Roche readout cannot return the
width: joint scaling of scale and width leaves the
readout unchanged at a different width. A single
critical-density readout cannot return the width
either, and the sign of the width is invisible to
every readout. Kill criteria are exact: cubed
Roche distance at or above sharp, intact and
disrupted at once, margin sign mismatch, equal
readouts at different widths under one system, or
disjoint common-width intervals each falsify the
candidate, no refit. Candidate only, no added
numbers, declared inputs only. Greg D. Partin C19
credited distinctly in the card and formalization,
not a coauthor, no C19 result used.
-/

namespace LeanPool.RocheLimitInterface

public section

theorem roche_sign_width_invisible
    {C P S H sigma : Rat} :
    rocheCube C P S H (-sigma)
      = C * P * (H / (H - sigma)) / S := by
  show C * P * (H / (H + -sigma)) / S
      = C * P * (H / (H - sigma)) / S
  grind

theorem degeneracy_obstruction
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    (¬ ∃ f : Rat -> Rat,
        ∀ C P S H sigma : Rat,
          0 < C → 0 < P → 0 < S → 0 < H → 0 < sigma
          → f (rocheCube C P S H sigma) = sigma)
      ∧ rocheCube C P S (2 * H) (2 * sigma)
          = rocheCube C P S H sigma
      ∧ (2 : Rat) * sigma ≠ sigma := by
  have hscale : rocheCube C P S (2 * H) (2 * sigma)
      = rocheCube C P S H sigma := by
    show C * P * soft (2 * H) (2 * sigma) / S
        = C * P * soft H sigma / S
    rw [soft_scaling 2 H sigma (by grind) (by grind)
      (by grind)]
  refine ⟨?_, hscale, by grind⟩
  intro h
  obtain ⟨f, hf⟩ := h
  have e1 := hf C P S H sigma hC hP hS hH hs
  have e2 := hf C P S (2 * H) (2 * sigma) hC hP hS
    (by grind) (by grind)
  rw [hscale] at e2
  grind

theorem falsification_kill_criteria
    {C P S H sigma x s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hs2 : 0 < s2) :
    ¬ sharpCube C P S ≤ rocheCube C P S H sigma
      ∧ ¬ (rocheCube C P S H sigma < x
          ∧ x < rocheCube C P S H sigma)
      ∧ ¬ (0 < margin C P S H sigma x
          ∧ margin C P S H sigma x < 0)
      ∧ (rocheCube C P S H sigma
            = rocheCube C P S H s2 → sigma = s2)
      ∧ ¬ (soft H sigma = 1) := by
  have hlt := rocheCube_lt_sharp hC hP hS hH hs
  refine ⟨by grind, by grind, by grind,
    fun h => width_unique_of_roche_eq
      hC hP hS hH hs hs2 h, ?_⟩
  have := soft_lt_one hH hs
  grind

theorem capstone_roche_limit_interface
    {C P S H sigma x : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hx : 0 < x) :
    rocheCube C P S H sigma
        = sharpCube C P S * soft H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S
      ∧ (rocheCube C P S H sigma < x
          ↔ H * (C * P / (S * x) - 1) < sigma)
      ∧ recoveredWidth C P S H
            (rocheCube C P S H sigma) = sigma
      ∧ critSat C P H sigma
            (rocheCube C P S H sigma) = S := by
  exact ⟨rocheCube_eq_sharp_mul_soft (by grind),
    rocheCube_lt_sharp hC hP hS hH hs,
    width_threshold_intact hC hP hS hH hs hx,
    recoveredWidth_roche hC hP hS hH hs,
    cross_readout_roche_critSat hC hP hS hH hs⟩
