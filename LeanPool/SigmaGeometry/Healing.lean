/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Obstruction

/-!
# Sigma geometry: healing-length and sigma readout bounds

Bounds are stated as squares so no square root is needed: a
nonnegative length with square `6 / 19` lies between explicit
rationals, and the sigma readout interval follows by monotonicity.
These are conditional bounds. They say what sigma would be if the
candidate healing length were derived; they do not derive it. The
derived sector healing length is the tangent one, bounded here as
well, and its sigma readout is strictly smaller.

Fence: continuum `xi` and the discrete decay length on record are
different numbers, separated below. A derivation must say which
one it produces. Sigma is not derived in this project.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Candidate healing length pinned to four decimals, as squares:
`0.5619^2 < 6 / 19 < 0.5620^2`. -/
theorem xi_bounds_sq :
    (5619 / 10000 : Rat) * (5619 / 10000) < xiSqCandidate
      ∧ xiSqCandidate < (5620 / 10000 : Rat) * (5620 / 10000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Candidate healing length pinned to five decimals, as squares. -/
theorem xi_bounds_sq_fine :
    (56195 / 100000 : Rat) * (56195 / 100000) < xiSqCandidate
      ∧ xiSqCandidate
        < (56196 / 100000 : Rat) * (56196 / 100000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Tangent healing length pinned to four decimals, as squares:
`0.1823^2 < 12 / 361 < 0.1824^2`. -/
theorem tangent_xi_bounds_sq :
    (1823 / 10000 : Rat) * (1823 / 10000) < tangentRatio
      ∧ tangentRatio < (1824 / 10000 : Rat) * (1824 / 10000) := by
  simp [tangentRatio]
  constructor <;> grind

/-- Tangent healing length pinned to five decimals, as squares. -/
theorem tangent_xi_bounds_sq_fine :
    (18232 / 100000 : Rat) * (18232 / 100000) < tangentRatio
      ∧ tangentRatio
        < (18233 / 100000 : Rat) * (18233 / 100000) := by
  simp [tangentRatio]
  constructor <;> grind

/-- From squared bounds to length bounds: any nonnegative `xi` with
`xi * xi = 6 / 19` lies in `(0.5619, 0.5620)`. The hypothesis is
the candidate; nothing here produces such an `xi` from the action. -/
theorem xi_bounds_of_sq_eq {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = xiSqCandidate) :
    5619 / 10000 < xi ∧ xi < 5620 / 10000 := by
  obtain ⟨h1, h2⟩ := xi_bounds_sq
  constructor
  · apply lt_of_sq_lt_sq_nonneg (by grind) hxi
    rw [h]; exact h1
  · apply lt_of_sq_lt_sq_nonneg hxi (by grind)
    rw [h]; exact h2

theorem tangent_xi_bounds_of_sq_eq {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = tangentRatio) :
    1823 / 10000 < xi ∧ xi < 1824 / 10000 := by
  obtain ⟨h1, h2⟩ := tangent_xi_bounds_sq
  constructor
  · apply lt_of_sq_lt_sq_nonneg (by grind) hxi
    rw [h]; exact h1
  · apply lt_of_sq_lt_sq_nonneg hxi (by grind)
    rw [h]; exact h2

/-- Uniqueness: at most one nonnegative healing length has a given
square, so candidate and tangent lengths cannot be confused by a
branch choice. -/
theorem healing_length_unique {xi eta : Rat}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (h : xi * xi = eta * eta) : xi = eta :=
  eq_of_sq_eq_sq_nonneg hxi heta h

/-- Candidate length exceeds tangent length, from the squared
bounds alone: `0.1824 < 0.5619` separates the intervals. -/
theorem tangent_xi_lt_candidate_xi {xiT xiC : Rat}
    (hT : 0 ≤ xiT) (hC : 0 ≤ xiC)
    (hTeq : xiT * xiT = tangentRatio)
    (hCeq : xiC * xiC = xiSqCandidate) :
    xiT < xiC := by
  have hbT := (tangent_xi_bounds_of_sq_eq hT hTeq).2
  have hbC := (xi_bounds_of_sq_eq hC hCeq).1
  grind

/-- Ratio of the lengths, as squares: the candidate-to-tangent
length ratio lies between `3.08` and `3.09`, since its square is
`19 / 2` and `3.08^2 < 19 / 2 < 3.09^2`. -/
theorem length_ratio_bounds_sq :
    (308 / 100 : Rat) * (308 / 100) < 19 / 2
      ∧ (19 : Rat) / 2 < (309 / 100) * (309 / 100) := by
  constructor <;> grind

theorem length_ratio_bounds {r : Rat} (hr : 0 ≤ r)
    (h : r * r = 19 / 2) :
    308 / 100 < r ∧ r < 309 / 100 := by
  obtain ⟨h1, h2⟩ := length_ratio_bounds_sq
  constructor
  · apply lt_of_sq_lt_sq_nonneg (by grind) hr
    rw [h]; exact h1
  · apply lt_of_sq_lt_sq_nonneg hr (by grind)
    rw [h]; exact h2

/-- Definition fence: the discrete decay length on record,
`0.6240377321266803`, is separated from the continuum candidate
`xi < 0.5620`. They are different numbers; a derivation must say
which it produces. -/
theorem discrete_continuum_separated :
    (5620 / 10000 : Rat) < 6240 / 10000 := by grind

theorem discrete_above_candidate_xi {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = xiSqCandidate) :
    xi < 6240 / 10000 := by
  have hb := (xi_bounds_of_sq_eq hxi h).2
  grind

/-! ## Sigma readout intervals

Sigma readout is linear in `xi` in the stated convention, so length
intervals map to sigma intervals exactly. Candidate sigma and
tangent sigma intervals are disjoint, with tangent below. -/

theorem sigma_interval_of_xi_bounds {xi : Rat}
    (h1 : 5619 / 10000 < xi) (h2 : xi < 5620 / 10000) :
    855 * (5619 / 10000) < sigmaScaled xi
      ∧ sigmaScaled xi < 855 * (5620 / 10000) := by
  constructor
  · have h := sigmaScaled_strictMono h1
    simp [sigmaScaled] at h ⊢
    grind
  · have h := sigmaScaled_strictMono h2
    simp [sigmaScaled] at h ⊢
    grind

theorem sigma_candidate_interval {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = xiSqCandidate) :
    855 * (5619 / 10000) < sigmaScaled xi
      ∧ sigmaScaled xi < 855 * (5620 / 10000) := by
  obtain ⟨h1, h2⟩ := xi_bounds_of_sq_eq hxi h
  exact sigma_interval_of_xi_bounds h1 h2

theorem sigma_tangent_interval {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = tangentRatio) :
    855 * (1823 / 10000) < sigmaScaled xi
      ∧ sigmaScaled xi < 855 * (1824 / 10000) := by
  obtain ⟨h1, h2⟩ := tangent_xi_bounds_of_sq_eq hxi h
  constructor
  · have := sigmaScaled_strictMono h1
    simp [sigmaScaled] at this ⊢
    grind
  · have := sigmaScaled_strictMono h2
    simp [sigmaScaled] at this ⊢
    grind

/-- Derived sector sigma is the smaller one unless the geometry
normalization closes: tangent readout below candidate readout,
with disjoint intervals. -/
theorem sigma_sector_below_candidate {xiT xiC : Rat}
    (hT : xiT < 1824 / 10000) (hC : 5619 / 10000 < xiC) :
    sigmaScaled xiT < sigmaScaled xiC :=
  sigmaScaled_strictMono (by grind)

theorem sigma_intervals_disjoint :
    855 * (1824 / 10000 : Rat) < 855 * (5619 / 10000) := by grind

/-- Sigma readout determines `xi` uniquely in this convention, so
a measured sigma would pin the healing length with no ambiguity;
conversely no sigma value can be claimed without an `xi`. -/
theorem xi_of_sigmaScaled {xi eta : Rat}
    (h : sigmaScaled xi = sigmaScaled eta) : xi = eta :=
  sigmaScaled_injective h

/-! ## Healing width against a spacing

If a spacing `a` is supplied independently, the healing width
`xi * a` inherits product bounds. The spacing itself is not
supplied by this project; the carbon module states the conditional
spacing candidate and its fence. -/

theorem healing_width_bounds {xi a : Rat}
    (hxi1 : 5619 / 10000 < xi) (hxi2 : xi < 5620 / 10000)
    (ha1 : 128 / 100 < a) (ha2 : a < 129 / 100) :
    (5619 / 10000) * (128 / 100) < xi * a
      ∧ xi * a < (5620 / 10000) * (129 / 100) := by
  constructor
  · exact mul_lt_bounds_of_pos (by grind) (by grind) hxi1 ha1
  · exact mul_lt_bounds_of_pos (by grind) (by grind) hxi2 ha2

theorem healing_width_lt_spacing {xi a : Rat}
    (hxi : xi < 1) (ha : 0 < a) : xi * a < a := by
  have h := Rat.mul_lt_mul_of_pos_right hxi ha
  grind

theorem healing_width_pos {xi a : Rat}
    (hxi : 0 < xi) (ha : 0 < a) : 0 < xi * a :=
  Rat.mul_pos hxi ha

/-- Threshold form: a nonnegative length undershoots the candidate
exactly when its square undershoots `6 / 19`. Any claimed healing
length can be tested against the candidate by squaring alone. -/
theorem xi_lt_candidate_iff_sq {xi eta : Rat}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = xiSqCandidate) :
    xi < eta ↔ xi * xi < xiSqCandidate := by
  constructor
  · intro h
    have hsq := sq_lt_sq_of_nonneg hxi h
    rw [hetaSq] at hsq
    exact hsq
  · intro h
    apply lt_of_sq_lt_sq_nonneg hxi heta
    rw [hetaSq]
    exact h

theorem xi_gt_candidate_iff_sq {xi eta : Rat}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = xiSqCandidate) :
    eta < xi ↔ xiSqCandidate < xi * xi := by
  constructor
  · intro h
    have hsq := sq_lt_sq_of_nonneg heta h
    rw [hetaSq] at hsq
    exact hsq
  · intro h
    apply lt_of_sq_lt_sq_nonneg heta hxi
    rw [hetaSq]
    exact h

end

end LeanPool.SigmaGeometry
