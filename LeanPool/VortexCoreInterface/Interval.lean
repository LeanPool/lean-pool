/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

/-! # Vortex core interface: interval readouts

Interval angular readouts force sharp recovered
width-squared bounds with endpoints attained.
Speed on an inside-core radius interval is trapped
between endpoint speeds, and on an outside-core
interval between the reversed endpoint speeds,
because the profile turns over at the width.
Two radii sharing one width have overlapping
recovered intervals; disjoint recovered intervals
falsify a common width with errors included.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem recoveredSq_anti_readout
    {G r a1 a2 : Rat} (hG : 0 < G)
    (ha1 : 0 < a1) (h : a1 < a2) :
    recoveredSq G r a2 < recoveredSq G r a1 := by
  show G / a2 - r * r < G / a1 - r * r
  have hdiv : G / a2 < G / a1 := by
    rw [div_lt_div_of_pos (by grind) ha1]
    have hpos : 0 < G * (a2 - a1) :=
      Rat.mul_pos hG (by grind)
    grind
  grind

theorem recoveredSq_bounds_of_angular_interval
    {G sigma r lo hi : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ angular G sigma r)
    (h2 : angular G sigma r ≤ hi) :
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo := by
  have hrec := recoveredSq_angular (G := G) (r := r) hG hs
  constructor
  · by_cases he : angular G sigma r = hi
    · rw [← hrec, ← he]
      grind
    · have hlt : angular G sigma r < hi := by grind
      have hanti : recoveredSq G r hi
          < recoveredSq G r (angular G sigma r) :=
        recoveredSq_anti_readout hG
          (angular_pos hG hs) hlt
      grind
  · by_cases he : lo = angular G sigma r
    · rw [← hrec, ← he]
      grind
    · have hlt : lo < angular G sigma r := by grind
      have hanti : recoveredSq G r (angular G sigma r)
          < recoveredSq G r lo :=
        recoveredSq_anti_readout hG hlo hlt
      grind

theorem recoveredSq_endpoint_attained
    {G r lo hi : Rat} :
    recoveredSq G r hi ≤ recoveredSq G r hi
      ∧ recoveredSq G r lo ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi := by
  refine ⟨by grind, by grind, ?_⟩
  show (G / lo - r * r) - (G / hi - r * r)
      = G / lo - G / hi
  grind

theorem speed_mem_inside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) (h3 : hi ≤ sigma) :
    speed G sigma lo ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma hi := by
  constructor
  · by_cases he : lo = r
    · rw [he]
      grind
    · have hlt : lo < r := by grind
      have hmono := speed_mono_inside hG hs hlo hlt
        (by grind : r ≤ sigma)
      grind
  · by_cases he : r = hi
    · rw [he]
      grind
    · have hlt : r < hi := by grind
      have hmono := speed_mono_inside hG hs
        (by grind : (0 : Rat) < r) hlt h3
      grind

theorem speed_mem_outside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : sigma ≤ lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) :
    speed G sigma hi ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma lo := by
  constructor
  · by_cases he : r = hi
    · rw [he]
      grind
    · have hlt : r < hi := by grind
      have hmono := speed_mono_outside hG hs
        (by grind : sigma ≤ r) hlt
      grind
  · by_cases he : lo = r
    · rw [he]
      grind
    · have hlt : lo < r := by grind
      have hmono := speed_mono_outside hG hs hlo hlt
      grind

theorem speed_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) (hr : 0 < r) :
    speed G hi r ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G lo r := by
  constructor
  · by_cases he : sigma = hi
    · rw [he]
      grind
    · have hlt : sigma < hi := by grind
      have hanti := speed_anti_width hG
        (by grind : (0 : Rat) < sigma) hlt hr
      grind
  · by_cases he : lo = sigma
    · rw [he]
      grind
    · have hlt : lo < sigma := by grind
      have hanti := speed_anti_width hG hlo hlt hr
      grind

theorem angular_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) :
    angular G hi r ≤ angular G sigma r
      ∧ angular G sigma r ≤ angular G lo r := by
  constructor
  · by_cases he : sigma = hi
    · rw [he]
      grind
    · have hlt : sigma < hi := by grind
      have hanti : angular G hi r < angular G sigma r :=
        angular_anti_width hG
          (by grind : (0 : Rat) < sigma) hlt
      grind
  · by_cases he : lo = sigma
    · rw [he]
      grind
    · have hlt : lo < sigma := by grind
      have hanti : angular G sigma r < angular G lo r :=
        angular_anti_width hG hlo hlt
      grind

theorem common_width_overlap
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ angular G sigma r1)
    (hb1 : angular G sigma r1 ≤ hi1)
    (ha2 : lo2 ≤ angular G sigma r2)
    (hb2 : angular G sigma r2 ≤ hi2) :
    recoveredSq G r1 hi1 ≤ recoveredSq G r2 lo2
      ∧ recoveredSq G r2 hi2
        ≤ recoveredSq G r1 lo1 := by
  have hb1' := recoveredSq_bounds_of_angular_interval
    hG hs hlo1 ha1 hb1
  have hb2' := recoveredSq_bounds_of_angular_interval
    hG hs hlo2 ha2 hb2
  constructor <;> grind

theorem disjoint_recovered_falsifies
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (hdis : recoveredSq G r2 lo2
      < recoveredSq G r1 hi1) :
    ¬ (lo1 ≤ angular G sigma r1
      ∧ angular G sigma r1 ≤ hi1
      ∧ lo2 ≤ angular G sigma r2
      ∧ angular G sigma r2 ≤ hi2) := by
  intro h
  have hover := common_width_overlap hG hs hlo1 hlo2
    h.1 h.2.1 h.2.2.1 h.2.2.2
  grind

/-! ## Main declarations: interval -/

theorem interval_readout_bounds
    {G sigma r lo hi : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ angular G sigma r)
    (h2 : angular G sigma r ≤ hi) :
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma := by
  have hb := recoveredSq_bounds_of_angular_interval
    hG hs hlo h1 h2
  refine ⟨hb.1, hb.2, ?_, recoveredSq_angular hG hs⟩
  show (G / lo - r * r) - (G / hi - r * r)
      = G / lo - G / hi
  grind

theorem interval_width_bounds
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (hr : 0 < r) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    (hi ≤ sigma
      → speed G sigma lo ≤ speed G sigma r
        ∧ speed G sigma r ≤ speed G sigma hi)
      ∧ (sigma ≤ lo
        → speed G sigma hi ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G sigma lo)
      ∧ (lo ≤ sigma → sigma ≤ hi
        → speed G hi r ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G lo r) := by
  refine ⟨fun h => speed_mem_inside_interval
      hG hs hlo h1 h2 h,
    fun h => speed_mem_outside_interval hG hs h h1 h2,
    fun ha hb => speed_mem_width_interval
      hG hlo ha hb hr⟩

theorem interval_common_width
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2) :
    (lo1 ≤ angular G sigma r1
      → angular G sigma r1 ≤ hi1
      → lo2 ≤ angular G sigma r2
      → angular G sigma r2 ≤ hi2
      → recoveredSq G r1 hi1 ≤ recoveredSq G r2 lo2
        ∧ recoveredSq G r2 hi2
          ≤ recoveredSq G r1 lo1)
      ∧ (recoveredSq G r2 lo2
          < recoveredSq G r1 hi1
        → ¬ (lo1 ≤ angular G sigma r1
          ∧ angular G sigma r1 ≤ hi1
          ∧ lo2 ≤ angular G sigma r2
          ∧ angular G sigma r2 ≤ hi2)) := by
  refine ⟨fun a b c d => common_width_overlap
      hG hs hlo1 hlo2 a b c d,
    fun hdis => disjoint_recovered_falsifies
      hG hs hlo1 hlo2 hdis⟩
