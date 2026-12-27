/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

/-! # Vortex core interface: obstructions and kill criteria

A single speed readout cannot return the width:
joint scaling of coefficient, width, and radius
leaves speed unchanged at a different width. A
single angular readout cannot return the width
either, and the sign of the width is invisible to
every readout. Kill criteria are exact: speed
above peak, reciprocal radii reading unequal
speeds, speed falling inside the core or rising
outside it, circulation fraction at or above one,
or speed at or above sharp each falsify the
candidate, no refit. Candidate only, no added
numbers, declared inputs only. Greg D. Partin C19
credited distinctly in the card and
formalization, not a coauthor, no C19 result used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem speed_sign_width (G sigma r : Rat) :
    speed G (-sigma) r = speed G sigma r := by
  show G * r / (r * r + (-sigma) * (-sigma))
      = G * r / (r * r + sigma * sigma)
  grind

theorem angular_sign_width (G sigma r : Rat) :
    angular G (-sigma) r = angular G sigma r := by
  show G / (r * r + (-sigma) * (-sigma))
      = G / (r * r + sigma * sigma)
  grind

theorem no_speed_function_returns_width :
    ¬ ∃ f : Rat → Rat, ∀ G sigma r : Rat,
      0 < G → 0 < sigma → 0 < r
      → f (speed G sigma r) = sigma := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 1 1 (by grind) (by grind) (by grind)
  have h2 := hf 2 2 2 (by grind) (by grind) (by grind)
  have heq : speed 2 2 2 = speed 1 1 1 := by
    show 2 * 2 / (2 * 2 + 2 * 2)
        = 1 * 1 / (1 * 1 + 1 * 1)
    grind
  rw [heq] at h2
  grind

theorem no_angular_function_returns_width :
    ¬ ∃ f : Rat → Rat, ∀ G sigma r : Rat,
      0 < G → 0 < sigma → 0 < r
      → f (angular G sigma r) = sigma := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 1 1 (by grind) (by grind) (by grind)
  have h2 := hf 4 2 2 (by grind) (by grind) (by grind)
  have heq : angular 4 2 2 = angular 1 1 1 := by
    show 4 / (2 * 2 + 2 * 2) = 1 / (1 * 1 + 1 * 1)
    grind
  rw [heq] at h2
  grind

theorem no_speed_function_returns_radius :
    ¬ ∃ f : Rat → Rat, ∀ G sigma r : Rat,
      0 < G → 0 < sigma → 0 < r
      → f (speed G sigma r) = r := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 := hf 1 2 1 (by grind) (by grind) (by grind)
  have h2 := hf 1 2 4 (by grind) (by grind) (by grind)
  have heq : speed 1 2 4 = speed 1 2 1 := by
    show 1 * 4 / (4 * 4 + 2 * 2)
        = 1 * 1 / (1 * 1 + 2 * 2)
    grind
  rw [heq] at h2
  grind

/-! ## Main declarations: falsification -/

theorem degeneracy_obstruction {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r) :
    (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
      0 < G2 → 0 < s2 → 0 < r2
      → f (speed G2 s2 r2) = s2)
      ∧ (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
        0 < G2 → 0 < s2 → 0 < r2
        → f (angular G2 s2 r2) = s2)
      ∧ (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
        0 < G2 → 0 < s2 → 0 < r2
        → f (speed G2 s2 r2) = r2)
      ∧ speed G (-sigma) r = speed G sigma r
      ∧ angular G (-sigma) r = angular G sigma r := by
  exact ⟨no_speed_function_returns_width,
    no_angular_function_returns_width,
    no_speed_function_returns_radius,
    speed_sign_width G sigma r,
    angular_sign_width G sigma r⟩

theorem falsification_kill_criteria
    {G sigma r r1 r2 : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 < r)
    (h1 : 0 < r1) (h2 : r1 < r2) :
    ¬ peakSpeed G sigma < speed G sigma r
      ∧ ¬ (r1 * r2 = sigma * sigma
        ∧ speed G sigma r1 ≠ speed G sigma r2)
      ∧ ¬ (r2 ≤ sigma
        ∧ speed G sigma r2 ≤ speed G sigma r1)
      ∧ ¬ (sigma ≤ r1
        ∧ speed G sigma r1 ≤ speed G sigma r2)
      ∧ ¬ 1 ≤ circFrac sigma r
      ∧ ¬ sharpSpeed G r ≤ speed G sigma r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle := speed_le_peak hG hs (show (0 : Rat) ≤ r by grind)
    grind
  · intro h
    have heq : speed G sigma r1 = speed G sigma r2 :=
      speed_eq_of_product hs h.1
    grind
  · intro h
    have hmono := speed_mono_inside hG hs h1 h2 h.1
    grind
  · intro h
    have hmono := speed_mono_outside hG hs h.1 h2
    grind
  · have hlt : circFrac sigma r < 1 := circFrac_lt_one hs
    grind
  · have hlt := speed_lt_sharp hG hs hr
    grind

theorem capstone_vortex_core_interface
    {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 < r) :
    speed G sigma r ≤ peakSpeed G sigma
      ∧ speed G sigma sigma = peakSpeed G sigma
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ speed G sigma r < sharpSpeed G r
      ∧ circFrac sigma r < 1 := by
  exact ⟨speed_le_peak hG hs (show (0 : Rat) ≤ r by grind),
    speed_at_peak hs,
    speed_partner hs (by grind),
    recoveredSq_angular hG hs,
    recoveredWidthFromPeak_peak hG hs,
    speed_lt_sharp hG hs hr,
    circFrac_lt_one hs⟩

end

end VortexCoreInterface

end LeanPool
