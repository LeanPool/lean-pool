/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Basic

/-! # Orbital decay interface: interval feasibility

Interval decay-rate readouts force the width into sharp
bounds with endpoints attained and exact spans; interval
width readouts force the rate into sharp bounds; two
coefficients share the common width, so disjoint recovered
intervals falsify with errors included, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known orbital
decay relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.OrbitalDecayInterface

public section


theorem recoveredSigma_anti {k H y1 y2 : Rat} (hk : 0 < k)
    (hH : 0 < H) (hy1 : 0 < y1) (h : y1 < y2) :
    recoveredSigma k H y2 < recoveredSigma k H y1 := by
  unfold recoveredSigma
  have h1 : k / y2 < k / y1 := by
    rw [div_lt_div_of_pos (by grind) hy1]
    have hmul := Rat.mul_lt_mul_of_pos_left h hk
    grind
  have := Rat.mul_lt_mul_of_pos_left
    (show k / y2 - 1 < k / y1 - 1 by grind) hH
  grind

theorem recoveredSigma_anti_le {k H y1 y2 : Rat} (hk : 0 < k)
    (hH : 0 < H) (hy1 : 0 < y1) (h : y1 ≤ y2) :
    recoveredSigma k H y2 ≤ recoveredSigma k H y1 := by
  by_cases he : y1 = y2
  · rw [he]; grind
  · have := recoveredSigma_anti hk hH hy1 (show y1 < y2 by grind)
    grind

theorem recoveredSigma_span {k H lo hi : Rat} (_hk : 0 < k)
    (_hH : 0 < H) (hlo : 0 < lo) (hhi : 0 < hi) :
    recoveredSigma k H lo - recoveredSigma k H hi
      = H * k * (hi - lo) / (lo * hi) := by
  unfold recoveredSigma
  have e1 : lo ≠ 0 := by grind
  have e2 : hi ≠ 0 := by grind
  grind

theorem rate_span_width {k H lo hi : Rat} (_hk : 0 < k)
    (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    rate k H lo - rate k H hi
      = k * H * (hi - lo) / ((H + lo) * (H + hi)) := by
  unfold rate soft
  have e1 : H + lo ≠ 0 := by grind
  have e2 : H + hi ≠ 0 := by grind
  grind

/-- Main: interval rate readout forces width into sharp
reversed bounds, endpoints attained, span exact. -/
theorem interval_rate_bounds {k H sigma lo hi : Rat}
    (hk : 0 < k) (hH : 0 < H) (_hs : 0 ≤ sigma)
    (hlo : 0 < lo) (h1 : lo ≤ rate k H sigma)
    (h2 : rate k H sigma ≤ hi) :
    recoveredSigma k H hi ≤ sigma
    ∧ sigma ≤ recoveredSigma k H lo
    ∧ recoveredSigma k H lo - recoveredSigma k H hi
      = H * k * (hi - lo) / (lo * hi)
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma k H y = recoveredSigma k H hi)
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma k H y = recoveredSigma k H lo) := by
  have hrate : 0 < rate k H sigma := by grind
  have hhi : 0 < hi := by grind
  have e := recoveredSigma_rate (k := k) (H := H)
    (sigma := sigma) hk hH _hs
  refine ⟨?_, ?_, recoveredSigma_span hk hH hlo hhi,
    ⟨hi, by grind, by grind, rfl⟩, ⟨lo, by grind, by grind, rfl⟩⟩
  · have := recoveredSigma_anti_le hk hH hrate h2; grind
  · have := recoveredSigma_anti_le hk hH hlo h1; grind

/-- Main: interval width readout forces rate into sharp
reversed bounds, endpoints attained, span exact. -/
theorem interval_width_bounds {k H lo hi : Rat}
    (hk : 0 < k) (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    rate k H hi ≤ rate k H lo
    ∧ (∀ s : Rat, lo ≤ s → s ≤ hi →
        rate k H hi ≤ rate k H s ∧ rate k H s ≤ rate k H lo)
    ∧ rate k H lo - rate k H hi
      = k * H * (hi - lo) / ((H + lo) * (H + hi))
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ rate k H s = rate k H hi)
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ rate k H s = rate k H lo) := by
  have hle : ∀ {s1 s2 : Rat}, 0 ≤ s1 → s1 ≤ s2 →
      rate k H s2 ≤ rate k H s1 := by
    intro s1 s2 hs1 h
    by_cases he : s1 = s2
    · rw [he]; grind
    · have := rate_anti_width hk hH hs1 (show s1 < s2 by grind)
      grind
  exact ⟨hle hlo hhi,
    fun s hs1 hs2 => ⟨hle (by grind) hs2, hle hlo hs1⟩,
    rate_span_width hk hH hlo hhi,
    ⟨hi, hhi, by grind, rfl⟩, ⟨lo, by grind, hhi, rfl⟩⟩

/-- Main: two rate intervals at two coefficients share the
common width; disjoint recovered intervals falsify. -/
theorem interval_common_width {k1 k2 H sigma lo1 hi1 lo2 hi2 : Rat}
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ rate k1 H sigma) (ha2 : rate k1 H sigma ≤ hi1)
    (hb1 : lo2 ≤ rate k2 H sigma) (hb2 : rate k2 H sigma ≤ hi2) :
    recoveredSigma k1 H hi1 ≤ sigma
    ∧ sigma ≤ recoveredSigma k1 H lo1
    ∧ recoveredSigma k2 H hi2 ≤ sigma
    ∧ sigma ≤ recoveredSigma k2 H lo2
    ∧ ¬ (recoveredSigma k1 H lo1 < recoveredSigma k2 H hi2)
    ∧ ¬ (recoveredSigma k2 H lo2 < recoveredSigma k1 H hi1) := by
  have A := interval_rate_bounds hk1 hH hs hlo1 ha1 ha2
  have B := interval_rate_bounds hk2 hH hs hlo2 hb1 hb2
  refine ⟨A.1, A.2.1, B.1, B.2.1, fun h => by grind,
    fun h => by grind⟩

