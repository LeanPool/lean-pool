/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Sigma geometry: basic declared quantities and rational ratio algebra

Candidate only. The candidate healing-length squared `6 / 19` is
DECLARED in this project, not derived. The medium tangent ratio on
record is `12 / 361`, exactly a factor `19 / 2` below the candidate.
Sigma is not derived here or anywhere in this project: what is proved
is the exact arithmetic of the obstruction, of the geometry count
`6 / 19`, and of the one un-derived step (normalizing by site count
rather than by weight sum) on which the candidate would have to rest.

Core ratio results are exact `Rat` algebra. Healing-length and
spacing enclosures are stated over the reals in `Healing.lean` and
`Carbon.lean` (`Real.sqrt`, `Real.rpow`), because no rational squares
to `6 / 19` or `12 / 361` and no rational cubes to `20975 / 10000`:
the earlier rational-length hypotheses were vacuous and are removed.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Candidate healing-length squared, declared: `xi^2 = 6 / 19`.
Not derived in this project. -/
@[expose] def xiSqCandidate : Rat := 6 / 19

/-- Medium tangent ratio on record: stiffness `12` over mass-squared
`361`, i.e. `12 / 361`. This is the ratio the sector action earns. -/
@[expose] def tangentRatio : Rat := 12 / 361

/-- Sigma readout in scaled units, conditional only: `sigma = 8.55e-10 * xi`
in the stated coefficient convention, so `sigmaScaled xi = 855 * xi` is
sigma in units of `10^-12` IF a healing length `xi` is supplied and
identified. The coefficient is declared; `xi` is the missing input, so
this definition derives no sigma value by itself. -/
@[expose] def sigmaScaled (xi : Rat) : Rat := 855 * xi

/-- Sector healing ratio at density `rho` with pressure-like term `p`:
stiffness `K = 12 * rho / 361` over `S = rho + p`. -/
@[expose] def sectorRatio (rho p : Rat) : Rat :=
  (12 * rho / 361) / (rho + p)

/-! ## Rational ratio helpers

Small exact lemmas used across the project. Each is stated for
general rationals so the later characterizations are not tied to the
particular numbers `6`, `19`, `12`, `361`. -/

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
  have h3 : (b * c) * c⁻¹ = b := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one]
  rw [h3] at h2
  rw [Rat.div_def]
  exact h2

theorem div_lt_of_lt_mul {a b c : Rat} (hc : 0 < c)
    (h : a < b * c) : a / c < b := by
  have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have h2 := Rat.mul_lt_mul_of_pos_right h hinv
  have h3 : (b * c) * c⁻¹ = b := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one]
  rw [h3] at h2
  rw [Rat.div_def]
  exact h2

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
  have h3 : (a * c) * c⁻¹ = a := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one]
  rw [h3] at h2
  rw [Rat.div_def]
  exact h2

theorem lt_div_of_mul_lt {a b c : Rat} (hc : 0 < c)
    (h : a * c < b) : a < b / c := by
  have hinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  have h2 := Rat.mul_lt_mul_of_pos_right h hinv
  have h3 : (a * c) * c⁻¹ = a := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one]
  rw [h3] at h2
  rw [Rat.div_def]
  exact h2

/-- A ratio equals a target exactly when the numerator is the target
times the denominator. This is the uniqueness engine for every
threshold in the project: stiffness, mass-squared, denominator,
softening, and weight ratio are all read off from it. -/
theorem div_eq_iff_mul_eq {a b t : Rat} (hb : b ≠ 0) :
    a / b = t ↔ a = t * b := by
  constructor
  · intro h
    have h2 := congrArg (fun s => s * b) h
    grind
  · intro h
    rw [h]
    grind

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-- Common rescaling of numerator and denominator leaves a ratio
unchanged. Parallel channels and variable conversions are both
instances, so neither can move `12 / 361` to `6 / 19`. -/
theorem div_scale_cancel {a b t : Rat} (hb : b ≠ 0) (ht : t ≠ 0) :
    (t * a) / (t * b) = a / b := by grind

theorem div_div_scale_cancel {a b t : Rat} (hb : b ≠ 0) (ht : t ≠ 0) :
    (a / t) / (b / t) = a / b := by grind

/-- Squares are strictly monotone on nonnegative rationals. Stated
through the factorization `b^2 - a^2 = (b - a) * (b + a)` so no
square root is ever needed to bound a healing length. -/
theorem sq_lt_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a < b) :
    a * a < b * b := by
  have hsum : (0 : Rat) < b + a := by grind
  have hprod := Rat.mul_pos (show (0 : Rat) < b - a by grind) hsum
  have hfact : (b - a) * (b + a) = b * b - a * a := by grind
  grind

theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  by_cases hab : a = b
  · subst hab; grind
  · exact Rat.le_of_lt (sq_lt_sq_of_nonneg ha (by grind))

/-- Converse: for nonnegative `a`, `a^2 ≤ b^2` forces `a ≤ b` when
`b` is also nonnegative. Together with the previous lemma this makes
squared bounds and length bounds interchangeable. -/
theorem le_of_sq_le_sq_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  have _ha := ha
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * b < a * a := sq_lt_sq_of_nonneg hb (by grind)
    grind

theorem lt_of_sq_lt_sq_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  have _ha := ha
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * b ≤ a * a := sq_le_sq_of_nonneg hb (by grind)
    grind

/-- A nonnegative length is uniquely determined by its square: two
nonnegative rationals with the same square are equal. So a healing
length, if derived at all, has no sign or branch ambiguity. -/
theorem eq_of_sq_eq_sq_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a = b * b) : a = b :=
  Rat.le_antisymm
    (le_of_sq_le_sq_nonneg ha hb (by rw [h]; grind))
    (le_of_sq_le_sq_nonneg hb ha (by rw [h]; grind))

/-- Product bounds from factor bounds, all factors nonnegative.
Used to turn healing-length and spacing intervals into width
intervals without any floating point. -/
theorem mul_bounds_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d := by
  have step1 : a * c ≤ a * d := Rat.mul_le_mul_of_nonneg_left h2 ha
  have step2 : a * d ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_right h1 (by grind)
  grind

theorem mul_lt_bounds_of_pos {a b c d : Rat}
    (ha : 0 < a) (hc : 0 < c) (h1 : a < b) (h2 : c < d) :
    a * c < b * d := by
  have step1 : a * c < a * d := Rat.mul_lt_mul_of_pos_left h2 ha
  have step2 : a * d ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h1) (by grind)
  grind

/-! ## The declared numbers and the gap -/

theorem xiSqCandidate_pos : 0 < xiSqCandidate := by
  simp [xiSqCandidate]; grind

theorem tangentRatio_pos : 0 < tangentRatio := by
  simp [tangentRatio]; grind

theorem xiSqCandidate_lt_one : xiSqCandidate < 1 := by
  simp [xiSqCandidate]; grind

theorem tangentRatio_lt_one : tangentRatio < 1 := by
  simp [tangentRatio]; grind

/-- The gate in one number: candidate over tangent is exactly
`19 / 2 = 9.5`. A derivation must supply this factor from the action
or the geometry, without using `S_c = 190` as an input. -/
theorem gap_factor : xiSqCandidate / tangentRatio = 19 / 2 := by
  simp [xiSqCandidate, tangentRatio]; grind

theorem candidate_above_tangent : tangentRatio < xiSqCandidate := by
  simp [xiSqCandidate, tangentRatio]; grind

theorem tangent_is_not_candidate : tangentRatio ≠ xiSqCandidate := by
  simp [tangentRatio, xiSqCandidate]; grind

/-- The gap factor is itself above every parallel-channel or
conversion factor of `1`: rescaling cannot supply any of `19 / 2`. -/
theorem gap_factor_gt_one : (1 : Rat) < 19 / 2 := by grind

theorem candidate_eq_gap_mul_tangent :
    xiSqCandidate = (19 / 2) * tangentRatio := by
  simp [xiSqCandidate, tangentRatio]; grind

/-- Factorizations that recur throughout: `361 = 19 * 19` is the
mass-squared, `38 = 2 * 19` the first-derivative response scale, and
their ratio is the same gap factor `19 / 2`. -/
theorem response_scale_vs_mass_sq :
    (2 : Rat) * 19 = 38 ∧ (19 : Rat) * 19 = 361
      ∧ (361 : Rat) / 38 = 19 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem sigmaScaled_zero : sigmaScaled 0 = 0 := by simp [sigmaScaled]

theorem sigmaScaled_linear (a b : Rat) :
    sigmaScaled (a + b) = sigmaScaled a + sigmaScaled b := by
  simp [sigmaScaled]; grind

theorem sigmaScaled_mono {a b : Rat} (h : a ≤ b) :
    sigmaScaled a ≤ sigmaScaled b := by
  unfold sigmaScaled
  exact Rat.mul_le_mul_of_nonneg_left h (by grind)

theorem sigmaScaled_strictMono {a b : Rat} (h : a < b) :
    sigmaScaled a < sigmaScaled b := by
  unfold sigmaScaled
  exact Rat.mul_lt_mul_of_pos_left h (by grind)

theorem sigmaScaled_injective {a b : Rat}
    (h : sigmaScaled a = sigmaScaled b) : a = b := by
  unfold sigmaScaled at h
  grind

theorem sigmaScaled_pos {xi : Rat} (h : 0 < xi) :
    0 < sigmaScaled xi := by
  unfold sigmaScaled
  exact Rat.mul_pos (by grind) h

end

end LeanPool.SigmaGeometry
