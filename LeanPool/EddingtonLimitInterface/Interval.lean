/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional

/-! # Eddington limit interface: interval feasibility

Critical-opacity intervals give algebraic bounds on the width and an exact span of the
algebraic endpoints. Width intervals in the nonnegative domain give attained critical-opacity
bounds. Disjoint algebraic width intervals exclude a shared width across two readouts.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section
theorem recoveredSigma_anti {lum k M H y1 y2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hy1 : 0 < y1) (h : y1 ≤ y2) :
    recoveredSigma lum k M H y2
      ≤ recoveredSigma lum k M H y1 := by
  unfold recoveredSigma
  have h1 : k * M / (y2 * lum) ≤ k * M / (y1 * lum) := by
    apply (div_le_div_of_pos (Rat.mul_pos (by grind) hlum)
      (Rat.mul_pos hy1 hlum)).mpr
    have h2 := Rat.mul_le_mul_of_nonneg_left h
      (show (0 : Rat) ≤ k * M * lum by
        exact Rat.mul_nonneg
          (Rat.mul_nonneg (by grind) (by grind)) (by grind))
    grind
  have h3 := Rat.mul_le_mul_of_nonneg_left
    (show k * M / (y2 * lum) - 1 ≤ k * M / (y1 * lum) - 1 by
      grind)
    (show (0 : Rat) ≤ H by grind)
  exact h3

theorem recoveredSigma_sub {lum k M H lo hi : Rat}
    (hlum : 0 < lum) (hlo : 0 < lo) (hhi : 0 < hi) :
    recoveredSigma lum k M H lo
        - recoveredSigma lum k M H hi
      = H * k * M / lum * ((hi - lo) / (lo * hi)) := by
  have difference := TauCeti.moebius_sub_moebius
    (a := -H) (b := H * k * M / lum) (c := 1) (d := 0)
    (w := hi) (t := lo) (by simpa using hhi.ne') (by simpa using hlo.ne')
  have numerator (readout : Rat) : -H * readout + H * k * M / lum =
      H * k * M / lum - H * readout := by ring
  simp only [one_mul, add_zero, mul_zero, zero_sub, numerator] at difference
  rw [recoveredSigma_fraction hlum.ne' hlo.ne', recoveredSigma_fraction hlum.ne' hhi.ne',
    difference]
  ring

theorem crit_anti_width_le {lum k M H s1 s2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 ≤ s2) :
    critOpacity lum k M H s2 ≤ critOpacity lum k M H s1 := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt : s1 < s2 := by grind
    have := crit_anti_width (s1 := s1) (s2 := s2) hlum hk hM hH h1 hlt
    grind

theorem crit_sub {lum k M H s1 s2 : Rat}
    (hH : 0 < H) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    critOpacity lum k M H s1 - critOpacity lum k M H s2
      = k * M * H / lum * ((s2 - s1) / ((H + s1) * (H + s2))) := by
  have hden1 : 0 < s1 + H := add_pos_of_nonneg_of_pos h1 hH
  have hden2 : 0 < s2 + H := add_pos_of_nonneg_of_pos h2 hH
  have difference := TauCeti.moebius_sub_moebius
    (a := 0) (b := H * k * M / lum) (c := 1) (d := H)
    (w := s2) (t := s1) (by simpa using hden2.ne') (by simpa using hden1.ne')
  rw [critOpacity_fraction, critOpacity_fraction]
  simp only [zero_mul, zero_add, one_mul, mul_one, zero_sub] at difference
  rw [difference, add_comm H s1, add_comm H s2]
  ring

/-- An opacity interval bounds the width between the algebraic inverses of its endpoints.
The span is exact for those inverses, which can include negative widths. -/
theorem interval_crit_bounds {lum k M H sigma lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hlo : 0 < lo)
    (h1 : lo ≤ critOpacity lum k M H sigma)
    (h2 : critOpacity lum k M H sigma ≤ hi) :
    recoveredSigma lum k M H hi ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k M H lo
    ∧ recoveredSigma lum k M H lo
        - recoveredSigma lum k M H hi
        = H * k * M / lum * ((hi - lo) / (lo * hi))
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma lum k M H y
          = recoveredSigma lum k M H lo)
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma lum k M H y
          = recoveredSigma lum k M H hi) := by
  have hrec := recoveredSigma_crit hlum hk hM hH hs
  have hhi : 0 < hi := by
    have := critOpacity_pos hlum hk hM hH hs; grind
  refine ⟨?_, ?_, recoveredSigma_sub hlum hlo hhi,
    ⟨lo, by grind, by grind, rfl⟩,
    ⟨hi, by grind, by grind, rfl⟩⟩
  · have h := recoveredSigma_anti hlum hk hM hH
      (critOpacity_pos hlum hk hM hH hs) h2
    rw [hrec] at h; exact h
  · have h := recoveredSigma_anti hlum hk hM hH hlo h1
    rw [hrec] at h; exact h

/-- A nonnegative width interval gives exact critical-opacity bounds, with attained
endpoints and an explicit span. -/
theorem interval_width_bounds {lum k M H lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    critOpacity lum k M H hi ≤ critOpacity lum k M H lo
    ∧ (∀ s : Rat, lo ≤ s → s ≤ hi →
        critOpacity lum k M H hi ≤ critOpacity lum k M H s
        ∧ critOpacity lum k M H s ≤ critOpacity lum k M H lo)
    ∧ critOpacity lum k M H lo - critOpacity lum k M H hi
        = k * M * H / lum * ((hi - lo) / ((H + lo) * (H + hi)))
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi
        ∧ critOpacity lum k M H s = critOpacity lum k M H lo)
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi
        ∧ critOpacity lum k M H s = critOpacity lum k M H hi) := by
  refine ⟨crit_anti_width_le hlum hk hM hH hlo hhi,
    fun s hs1 hs2 => ⟨
      crit_anti_width_le hlum hk hM hH (by grind) hs2,
      crit_anti_width_le hlum hk hM hH hlo hs1⟩,
    crit_sub hH hlo (by grind),
    ⟨lo, by grind, hhi, rfl⟩,
    ⟨hi, hhi, by grind, rfl⟩⟩

/-- If a nonnegative width fits two opacity intervals with positive lower bounds at known
positive masses and common positive luminosity, coefficient, and scale, their recovered
width intervals overlap. -/
theorem interval_common_width
    {lum k r1 r2 H sigma lo1 hi1 lo2 hi2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : 0 < r2) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ critOpacity lum k r1 H sigma)
    (hb1 : critOpacity lum k r1 H sigma ≤ hi1)
    (ha2 : lo2 ≤ critOpacity lum k r2 H sigma)
    (hb2 : critOpacity lum k r2 H sigma ≤ hi2) :
    recoveredSigma lum k r1 H hi1 ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k r1 H lo1
    ∧ recoveredSigma lum k r2 H hi2 ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k r2 H lo2
    ∧ recoveredSigma lum k r1 H hi1
        ≤ recoveredSigma lum k r2 H lo2
    ∧ recoveredSigma lum k r2 H hi2
        ≤ recoveredSigma lum k r1 H lo1 := by
  have a := interval_crit_bounds hlum hk h1 hH hs hlo1 ha1 hb1
  have b := interval_crit_bounds hlum hk h2 hH hs hlo2 ha2 hb2
  exact ⟨a.1, a.2.1, b.1, b.2.1,
    by grind, by grind⟩

end

end LeanPool.EddingtonLimitInterface
