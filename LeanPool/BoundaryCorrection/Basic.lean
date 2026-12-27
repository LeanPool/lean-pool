/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Boundary correction: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes one narrow test from Joseph
Bolle, "Boundary Correction Test for the Superfluid
Bubble Density Balance", Zenodo DOI
10.5281/zenodo.24760586 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source), against the
main-paper background DOI 10.5281/zenodo.24525538.
The test asks whether a density readout on the C19
lattice can reach the balance value `S_c = 190`, where
`S_c = 2 * Q1 / sum4`, without fitting a parameter to
the target. The C19 lattice foundation is Greg D.
Partin's construction (c19-core), credited distinctly;
Partin is not a coauthor here, and no derivation from
C19 dynamics is claimed.

Overlap fence, stated plainly. BounceInterface
(PR 1586) proves a sharp-interface reflection law,
stacks, lattice flux, cold-front boxes, and boundary
scatter attenuation. ColdFrontMeasured (PR 1597)
proves measurement theory for that law. This project
proves neither: there is no reflection coefficient, no
impedance ratio, no cold front, and no attenuation
load here. Its subject is the correction term itself:
a coefficient `c` applied to breakup bonds only,
modelled exactly as `corrected s0 w c = s0 - c * w`,
where `s0` is the uncorrected readout and `w` is the
declared breakup-bond weight (the sensitivity of the
readout to the coefficient). We characterize the sign
and magnitude of that term, exactly when it vanishes,
exactly when it dominates or overshoots, what the
reported route values do and do not establish, and
what would falsify the candidate. The missing step in
the source record, an action variation forcing the
coefficient before `S_c` is computed, stays missing
here and is fenced as such throughout.

Declared inputs, cited where used: balance target
190; `xi^2 = 6 / 19`; sixth-moment ratios 1 on axis
and `3 / 2` on diagonal, excess `1 / 2`; candidate
coefficient `3 / 361`; and the reported route values
in `ReportedRoutes`, which enter as reported decimals
from the source record, not as recomputed lattice
sums. Signed amplitudes: every miss and correction
below is signed, and is labelled signed where the
sign carries the content. All arithmetic is exact
over `Rat`; no floating point and no Mathlib.
-/

namespace LeanPool.BoundaryCorrection

public section

/-- Declared balance target `S_c = 190` in lattice
units, from the source record. A declared input,
not a derived value. -/
@[expose] def balanceTarget : Rat := 190

/-- Density-balance readout `S_c = 2 * Q1 / sum4`. -/
@[expose] def readout (q1 sum4 : Rat) : Rat :=
  2 * q1 / sum4

/-- Signed miss from balance: positive above target,
negative below. The sign is part of the content. -/
@[expose] def miss (s : Rat) : Rat := s - balanceTarget

/-- Candidate boundary coefficient from a sixth-moment
diagonal excess, a scale, and a denominator:
`excess * scale / denom`. The reported instance is
excess `1 / 2`, scale `6`, denominator `361`. -/
@[expose] def coeffOf (excess scale denom : Rat) : Rat :=
  excess * scale / denom

/-- Candidate coefficient by the `xi` route:
`xi^2 / 38`, with declared `xi^2 = 6 / 19`. -/
@[expose] def xiCoeff (xiSq : Rat) : Rat := xiSq / 38

/-- Multiplicative boundary factor `1 - c` applied to
breakup bonds only in the source record. -/
@[expose] def factor (c : Rat) : Rat := 1 - c

/-- Corrected readout. The coefficient acts only
through the declared breakup-bond weight `w`, so the
correction is `s0 - c * w`, not a global rescaling
of `s0`. That distinction is proved out in
`Regimes`. -/
@[expose] def corrected (s0 w c : Rat) : Rat :=
  s0 - c * w

/-- The signed correction term itself, `-c * w`. -/
@[expose] def correctionTerm (w c : Rat) : Rat :=
  -(c * w)

/-- The coefficient that would land exactly on
balance, `(s0 - 190) / w`. Naming it is not using
it: choosing the coefficient this way is the fitting
move the source record excludes, and `Falsification`
proves it is always available, hence no evidence. -/
@[expose] def crossingCoeff (s0 w : Rat) : Rat :=
  (s0 - balanceTarget) / w

/-- What a global rescaling would give instead,
`s0 * (1 - c)`, for contrast with breakup-only. -/
@[expose] def globalCorrected (s0 c : Rat) : Rat :=
  s0 * (1 - c)

/-! ## Division order helpers

Core `Rat` supplies the strict division comparisons;
the non-strict forms used throughout are derived here
once, from the strict forms and case split. -/

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem mul_nonpos_of_nonpos_of_nonneg
    {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind) hb
  grind

theorem mul_le_mul_of_nonpos_right
    {a b c : Rat} (h : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have m := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ -c by grind)
  grind

theorem div_le_div_of_le {a b d : Rat} (hd : 0 < d)
    (h : a ≤ b) : a / d ≤ b / d := by
  by_cases hlt : b / d < a / d
  · rw [Rat.div_lt_iff hd] at hlt
    have h2 : a / d * d = a := by grind
    grind
  · grind

theorem div_le_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem div_le_div_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have heq : c / d * b = (c * b) / d := by grind
  rw [div_le_iff_of_pos hb, heq, le_div_iff_of_pos hd]

/-! ## Readout and balance -/

theorem readout_eq (q1 sum4 : Rat) :
    readout q1 sum4 = 2 * q1 / sum4 := rfl

/-- Balance is exactly the ratio condition
`Q1 / sum4 = 95`, for nonzero `sum4`. -/
theorem readout_eq_target_iff {q1 sum4 : Rat}
    (h : sum4 ≠ 0) :
    readout q1 sum4 = balanceTarget ↔ q1 / sum4 = 95 := by
  unfold readout balanceTarget; grind

theorem miss_eq_zero_iff (s : Rat) :
    miss s = 0 ↔ s = balanceTarget := by
  unfold miss; grind

theorem miss_pos_iff (s : Rat) :
    0 < miss s ↔ balanceTarget < s := by
  unfold miss; grind

theorem miss_neg_iff (s : Rat) :
    miss s < 0 ↔ s < balanceTarget := by
  unfold miss; grind

/-- Signed miss is antisymmetric about the target:
equal distances on opposite sides give opposite
signed misses. -/
theorem miss_reflect (d : Rat) :
    miss (balanceTarget + d) = d
      ∧ miss (balanceTarget - d) = -d := by
  unfold miss; constructor <;> grind

/-! ## The candidate coefficient, two routes

The source record gives two routes to the same
rational: the sixth-moment excess route
`(1 / 2) * 6 / 361` and the `xi` route
`(6 / 19) / 38`. Their agreement is exact rational
arithmetic. It is not an action variation, and this
project does not present it as one. -/

theorem coeff_excess_route :
    coeffOf (1 / 2) 6 361 = 3 / 361 := by
  unfold coeffOf; grind

theorem coeff_xi_route :
    xiCoeff (6 / 19) = 3 / 361 := by
  unfold xiCoeff; grind

/-- Main: both declared routes give coefficient
`3 / 361`, and the breakup-bond factor is
`358 / 361`, strictly between `99 / 100` and `1`.
A small positive coefficient: the factor shrinks
breakup bonds, it does not amplify them. -/
theorem coeff_two_routes :
    coeffOf (1 / 2) 6 361 = 3 / 361
      ∧ xiCoeff (6 / 19) = 3 / 361
      ∧ factor (3 / 361) = 358 / 361
      ∧ 99 / 100 < factor (3 / 361)
      ∧ factor (3 / 361) < 1
      ∧ 0 < (3 : Rat) / 361
      ∧ (3 : Rat) / 361 < 1 / 100 := by
  unfold coeffOf xiCoeff factor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The diagonal excess itself: diagonal sixth-moment
ratio `3 / 2` minus axis ratio `1` is `1 / 2`.
Declared reported ratios, exact subtraction. -/
theorem diagonal_excess :
    (3 : Rat) / 2 - 1 = 1 / 2 := by grind

/-- If the diagonal and axis ratios agreed, the
excess, hence the coefficient, would vanish: the
correction is carried entirely by the excess. -/
theorem coeff_zero_excess (scale denom : Rat) :
    coeffOf 0 scale denom = 0 := by
  unfold coeffOf; grind

theorem coeff_pos_of_pos {excess scale denom : Rat}
    (he : 0 < excess) (hs : 0 < scale)
    (hd : 0 < denom) :
    0 < coeffOf excess scale denom := by
  unfold coeffOf
  rw [Rat.lt_div_iff hd]
  have := Rat.mul_pos he hs
  grind

theorem coeff_neg_of_neg_excess
    {excess scale denom : Rat}
    (he : excess < 0) (hs : 0 < scale)
    (hd : 0 < denom) :
    coeffOf excess scale denom < 0 := by
  unfold coeffOf
  have h : excess * scale < 0 := by
    have := Rat.mul_pos (show (0:Rat) < -excess by grind) hs
    grind
  rw [Rat.div_lt_iff hd]; grind

/-- Coefficient is linear in the excess: doubling the
excess doubles the coefficient. Sensitivity to the
sixth-moment input is exactly proportional, with no
hidden nonlinearity to absorb an error in it. -/
theorem coeff_linear_excess (excess scale denom k : Rat) :
    coeffOf (k * excess) scale denom
      = k * coeffOf excess scale denom := by
  unfold coeffOf; grind

theorem coeff_linear_scale (excess scale denom k : Rat) :
    coeffOf excess (k * scale) denom
      = k * coeffOf excess scale denom := by
  unfold coeffOf; grind

/-- The angle route constant: `75 / 38 = 2 - 1 / 38`,
the declared `tan k` of the second close route.
Exact identity; the angle itself is transcendental
territory and is not formalized here. -/
theorem angle_route_constant :
    (75 : Rat) / 38 = 2 - 1 / 38 := by grind

/-- Breakup midpoint geometry, squared: the breakup
point sits at distance `sqrt 2 / 2` from centre and
edge site, so its squared distance is `1 / 2`.
Carried squared, exactly, with no square root. -/
theorem breakup_midpoint_sq :
    (1 : Rat) / 2 + 1 / 2 = 1
      ∧ ((1 : Rat) / 2) * 2 = 1 := by
  constructor <;> grind

/-! ## Factor bounds -/

theorem factor_eq_one_iff (c : Rat) :
    factor c = 1 ↔ c = 0 := by
  unfold factor; grind

theorem factor_lt_one_iff (c : Rat) :
    factor c < 1 ↔ 0 < c := by
  unfold factor; grind

theorem factor_pos_iff (c : Rat) :
    0 < factor c ↔ c < 1 := by
  unfold factor; grind

theorem factor_neg_iff (c : Rat) :
    factor c < 0 ↔ 1 < c := by
  unfold factor; grind

/-- A coefficient in `(0, 1)` gives a factor in
`(0, 1)`: breakup bonds shrink toward zero and keep
their sign. The candidate `3 / 361` is in this
regime by `coeff_two_routes`. -/
theorem factor_mem_of_coeff_mem {c : Rat}
    (h0 : 0 < c) (h1 : c < 1) :
    0 < factor c ∧ factor c < 1 := by
  unfold factor; constructor <;> grind

/-- Factor is strictly decreasing in the coefficient:
a larger coefficient is always a stronger shrink. -/
theorem factor_anti {a b : Rat} (h : a < b) :
    factor b < factor a := by
  unfold factor; grind

theorem factor_injective {a b : Rat}
    (h : factor a = factor b) : a = b := by
  unfold factor at h; grind

/-! ## Corrected readout, first facts -/

theorem corrected_zero_coeff (s0 w : Rat) :
    corrected s0 w 0 = s0 := by
  unfold corrected; grind

theorem corrected_zero_weight (s0 c : Rat) :
    corrected s0 0 c = s0 := by
  unfold corrected; grind

theorem corrected_eq_add_term (s0 w c : Rat) :
    corrected s0 w c = s0 + correctionTerm w c := by
  unfold corrected correctionTerm; grind

/-- Main: signed miss after correction is the signed
miss before, minus `c * w`, exactly. Every sign,
magnitude, vanishing, and dominance statement in
this project is read off this identity. -/
theorem corrected_miss_eq (s0 w c : Rat) :
    miss (corrected s0 w c) = miss s0 - c * w := by
  unfold miss corrected balanceTarget; grind

theorem corrected_sub (s0 w c : Rat) :
    corrected s0 w c - s0 = correctionTerm w c := by
  unfold corrected correctionTerm; grind

/-- Exact secant: changing the coefficient from `a`
to `b` moves the readout by exactly `-(b - a) * w`.
The sensitivity is constant; there is no curvature
for a fitted coefficient to hide in. -/
theorem corrected_secant (s0 w a b : Rat) :
    corrected s0 w b - corrected s0 w a
      = -(b - a) * w := by
  unfold corrected; grind

theorem corrected_add_coeff (s0 w a b : Rat) :
    corrected s0 w (a + b)
      = corrected (corrected s0 w a) w b := by
  unfold corrected; grind

/-- Two successive corrections with weights `w1`, `w2`
and the same coefficient equal one correction with
the summed weight: breakup weights add. -/
theorem corrected_add_weight (s0 w1 w2 c : Rat) :
    corrected (corrected s0 w1 c) w2 c
      = corrected s0 (w1 + w2) c := by
  unfold corrected; grind

end

end LeanPool.BoundaryCorrection
