/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Muon protocol: declared inputs and decision vocabulary

Candidate model only. Claims only what is proved here.

This project formalizes the *decision protocol* around the
declared muon test, not the coupling model itself.  The
companion MuonAnomaly project (PR #1595) covers the kappa
overshoot intervals, forced coupling interval, and
falsification modes of `delta_a = kappa * 6931 * eps`; none of
those mains is repeated here, and `kappa` does not appear in
this project at all.  What is formalized here is what a
blinded, pre-registered analysis can and cannot decide:
offset-blinding equivariance, post-hoc threshold freedom,
interval verdicts and their inconclusive region, error-budget
composition and dominance, HVP method-comparison decision
rules, bin-count requirements at the declared signal size,
tolerance-agreement drift across bins, and selective-reporting
inflation.

Declared inputs, all qualified as rounded values stated in the
source papers and not derived or re-measured here: residual
38 with uncertainty 63, experimental uncertainty 14.8, lattice
uncertainty 62, HVP contributions 6931 (lattice) and 6845
(dispersive), total-prediction method gap 223 (all
`x10^-11`), and a protocol signal estimate of 0.3 to 0.5
sigma.  The residual significance 38/63 is under one sigma:
not a detection.  The coupling `kappa` of the companion model
is underived, and no theorem here derives it or claims nature
uses the coupling.  The C19 lattice foundation behind the
source model is Greg D. Partin's construction, credited here
as background; it is not part of this protocol formalization.

Sources, cited for background and declared inputs only: Joe
Bolle, Muon g-2 as a Local Probe of Universal Oscillation in
the Superfluid Bubble Universe,
https://doi.org/10.5281/zenodo.24525372, and Joe Bolle, A
Time-Binned Muon Test of Universal Oscillation in the
Superfluid Bubble Universe (muon test protocol),
https://doi.org/10.5281/zenodo.24614179.  Those Zenodo papers
are CC BY; this Lean development is original work by Joe
Bolle with Kai (AI assistant) and is licensed Apache-2.0.
The link from the papers to the declared numbers below is not
proved in Lean.
-/

namespace LeanPool.MuonProtocol

public section

/-! ## Rational helpers -/

/-- Absolute value on `Rat` (Lean core has no `Rat` abs lemmas
in the form needed here). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> grind

theorem absRat_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < absRat x := by
  have h1 := absRat_nonneg x
  have h2 : absRat x ≠ 0 := by
    intro hz; exact h (absRat_eq_zero_iff.mp hz)
  grind

/-- Triangle inequality for `absRat`; used for every error and
tolerance bound in this project. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  unfold absRat
  split <;> split <;> split <;> grind

theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_add_le x (-y)
  rw [absRat_neg] at h
  grind

/-- Reverse triangle inequality, in the form used to lower-bound
a separation from below. -/
theorem absRat_sub_absRat_le (x y : Rat) :
    absRat x - absRat y ≤ absRat (x - y) := by
  have h := absRat_add_le (x - y) y
  grind

theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
      absRat_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < x by grind)
        (show 0 < -y by grind)
      grind
    rw [absRat_of_nonneg hx, absRat_of_neg hy, absRat_of_neg hxy]
    grind
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < -x by grind)
        (show 0 < y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_nonneg hy, absRat_of_neg hxy]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_neg hy, absRat_of_nonneg hxy]
    grind

theorem absRat_le_iff {x c : Rat} :
    absRat x ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  unfold absRat; split <;> grind

theorem absRat_lt_iff {x c : Rat} :
    absRat x < c ↔ -c < x ∧ x < c := by
  unfold absRat; split <;> grind

/-- Product of two nonnegative-box quantities is monotone in
both factors. -/
theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

theorem mul_lt_mul_nonneg {a b c d : Rat}
    (hab : a < b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a * c < b * d := by
  have h1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Cancelling a positive factor from an inequality. -/
theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind

theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind

/-- Squares are nonnegative; the error-budget module works
with squared uncertainties throughout, since `Rat` has no
square root. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  by_cases hx : 0 < x
  · exact Rat.mul_pos hx hx
  · have hneg : x < 0 := by grind
    have hpos := Rat.mul_pos (show (0 : Rat) < -x by grind)
      (show (0 : Rat) < -x by grind)
    grind

/-- Squaring is monotone on nonnegative quantities: comparing
uncertainties is equivalent to comparing their squares. -/
theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul_nonneg h h ha ha

theorem sq_lt_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (h : a < b) : a * a < b * b := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
    exact sq_pos_of_ne (by grind)
  · exact mul_lt_mul_nonneg h (by grind) ha (by grind)

theorem le_of_sq_le_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * b < a * a :=
      sq_lt_sq_of_nonneg hb (by grind)
    grind

theorem lt_of_sq_lt_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * b ≤ a * a :=
      sq_le_sq_of_nonneg hb (by grind)
    grind

theorem sq_eq_sq_iff_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a * a = b * b ↔ a = b := by
  constructor
  · intro h
    have h1 : a ≤ b := le_of_sq_le_sq ha hb (by grind)
    have h2 : b ≤ a := le_of_sq_le_sq hb ha (by grind)
    grind
  · intro h; rw [h]

/-! ## Declared inputs (rounded, not derived) -/

/-- Declared residual, experiment minus lattice prediction,
`38 x10^-11` (muon paper).  Rounded input, not derived. -/
@[expose] def residual : Rat := 38

/-- Declared residual uncertainty, `63 x10^-11`.  The residual
is under one sigma against this uncertainty: not a
detection. -/
@[expose] def residualErr : Rat := 63

/-- Declared experimental uncertainty, `14.8 x10^-11`. -/
@[expose] def expErr : Rat := 148 / 10

/-- Declared lattice-prediction uncertainty, `62 x10^-11`.
This is the dominant term of the error budget; see
`ErrorBudget.lean`. -/
@[expose] def latticeErr : Rat := 62

/-- Declared lattice-QCD HVP contribution, `6931 x10^-11`. -/
@[expose] def hvpLattice : Rat := 6931

/-- Declared dispersive HVP contribution, `6845 x10^-11`. -/
@[expose] def hvpDispersive : Rat := 6845

/-- Declared shift of the total prediction when the lattice
HVP value was adopted, `223 x10^-11`.  This is a declared
total-prediction shift; the two rounded HVP values above
differ by only 86.  The companion MuonAnomaly project audits
that arithmetic gap; here 223 is used only as the declared
method-comparison separation, with the qualification kept. -/
@[expose] def methodGap : Rat := 223

/-- Lower end of the protocol paper's declared signal-size
estimate, 0.3 sigma.  An estimate, not a prediction derived
from the coupling; no amplitude in `x10^-11` is stated. -/
@[expose] def signalLo : Rat := 3 / 10

/-- Upper end of the declared signal-size estimate, 0.5
sigma.  Even the top of the range is below one sigma in a
single bin. -/
@[expose] def signalHi : Rat := 1 / 2

theorem residual_pos : 0 < residual := by
  unfold residual; grind

theorem residual_lt_residualErr : residual < residualErr := by
  unfold residual residualErr; grind

/-- The declared residual is under one sigma: `38/63 < 1`.
Stated as arithmetic on declared rounded inputs; it is not a
detection and does not confirm the model. -/
theorem residual_under_one_sigma :
    residual / residualErr < 1 ∧ residual / residualErr > 3 / 5 := by
  unfold residual residualErr; grind

theorem expErr_pos : 0 < expErr := by unfold expErr; grind

theorem latticeErr_pos : 0 < latticeErr := by
  unfold latticeErr; grind

theorem expErr_lt_latticeErr : expErr < latticeErr := by
  unfold expErr latticeErr; grind

theorem signalLo_pos : 0 < signalLo := by
  unfold signalLo; grind

theorem signalLo_lt_signalHi : signalLo < signalHi := by
  unfold signalLo signalHi; grind

theorem signalHi_lt_one : signalHi < 1 := by
  unfold signalHi; grind

theorem methodGap_pos : 0 < methodGap := by
  unfold methodGap; grind

theorem hvpLattice_pos : 0 < hvpLattice := by decide

theorem hvpDispersive_lt_lattice :
    hvpDispersive < hvpLattice := by
  unfold hvpDispersive hvpLattice; grind

/-! ## Decision vocabulary -/

/-- A threshold test: outcome `x` passes threshold `t` when
`t ≤ x`.  Pre-registration is the choice of `t` before `x` is
seen; `Blinding.lean` proves what choosing `t` after seeing
`x` can always achieve. -/
@[expose] def passes (t x : Rat) : Prop := t ≤ x

theorem passes_iff {t x : Rat} : passes t x ↔ t ≤ x := Iff.rfl

/-- Raising a pre-registered threshold can only turn passes
into failures, never the reverse: the verdict is monotone in
the threshold. -/
theorem passes_antitone_threshold {s t x : Rat} (h : s ≤ t)
    (hp : passes t x) : passes s x := by
  unfold passes at *; grind

theorem passes_mono_outcome {t x y : Rat} (h : x ≤ y)
    (hp : passes t x) : passes t y := by
  unfold passes at *; grind

/-- Membership in a closed interval, the form an uncertainty
statement takes in this protocol: central value plus or minus
a radius, or a bin range. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

theorem inInterval_self {x : Rat} : InInterval x x x :=
  ⟨by grind, by grind⟩

theorem inInterval_mid_radius {c r x : Rat} :
    InInterval (c - r) (c + r) x ↔ absRat (x - c) ≤ r := by
  unfold InInterval
  rw [absRat_le_iff]
  constructor <;> intro h <;> grind

theorem inInterval_width {lo hi x : Rat}
    (h : InInterval lo hi x) : lo ≤ hi := by
  unfold InInterval at h; grind

/-- The interval lies strictly above the threshold: every
value it allows passes, with margin. -/
@[expose] def DecidesAbove (lo _hi t : Rat) : Prop := t < lo

/-- The interval lies strictly below the threshold: every
value it allows fails, with margin. -/
@[expose] def DecidesBelow (_lo hi t : Rat) : Prop := hi < t

/-- The interval contains the threshold: values on both sides
of the decision boundary are allowed, so the protocol cannot
decide at this precision. -/
@[expose] def Straddles (lo hi t : Rat) : Prop :=
  lo ≤ t ∧ t ≤ hi

theorem decidesAbove_passes {lo hi t x : Rat}
    (hd : DecidesAbove lo hi t) (hx : InInterval lo hi x) :
    passes t x := by
  unfold DecidesAbove InInterval passes at *; grind

theorem decidesBelow_not_passes {lo hi t x : Rat}
    (hd : DecidesBelow lo hi t) (hx : InInterval lo hi x) :
    ¬ passes t x := by
  unfold DecidesBelow InInterval passes at *; grind

/-- Two quantities agree within tolerance `tol`: the
repeatability criterion for comparing phase or amplitude
across time bins.  `Methods.lean` proves this relation is
not transitive, so bin-to-bin agreement alone cannot certify
a repeating pattern. -/
@[expose] def AgreesWithin (tol x y : Rat) : Prop :=
  absRat (x - y) ≤ tol

theorem agreesWithin_refl {tol x : Rat} (h : 0 ≤ tol) :
    AgreesWithin tol x x := by
  unfold AgreesWithin
  have : x - x = 0 := by grind
  rw [this]
  simp [absRat, h]

theorem agreesWithin_symm {tol x y : Rat}
    (h : AgreesWithin tol x y) : AgreesWithin tol y x := by
  unfold AgreesWithin at *
  have h1 : y - x = -(x - y) := by grind
  rw [h1, absRat_neg]
  exact h

theorem agreesWithin_mono_tol {s t x y : Rat} (h : s ≤ t)
    (ha : AgreesWithin s x y) : AgreesWithin t x y := by
  unfold AgreesWithin at *; grind

end

end LeanPool.MuonProtocol
