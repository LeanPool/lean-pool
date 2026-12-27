/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Verification protocol: discrepancy, thresholds, decisive boxes

Candidate model only. Claims only what Lean proves.

This project formalizes the verification discipline of the
declared theory gates in Joseph Bolle, "Verification of the
Superfluid Bubble Universe Framework: Lattice Reproduction,
Density Sectors, and Cosmological Checks",
https://doi.org/10.5281/zenodo.24611128 (CC BY background
record, distinct from this Apache-2.0 Lean source by Joe
Bolle with Kai). That paper's rule is: PASS means checked,
OPEN means not proven yet, FIT means numbers were chosen to
hit a target, FAIL means tested and did not hold. A passed
check is separated from an open gate, and no passed check is
a proof of the framework.

The mathematics here is the generic-but-substantive theory
that discipline needs, stated over exact rationals with no
statistical model smuggled in: what a pass/fail threshold
decides and what it cannot, when two error boxes are
decisively separated, how raising a decision threshold
trades false positives against false negatives on any finite
score list, when a parameter is identifiable from an
observation and when matching a target is only fitting, how
errors propagate through products and quotients, why
agreement between reproductions is not correctness, a finite
Chebyshev counting bound, union and Bonferroni bounds for
many simultaneous gates, look-elsewhere inflation under
repeated looks, alpha spending, Bayes-odds threshold
crossing, and sound composition of a gate ledger. The final
module applies the ledger logic to the declared checks,
open gates, and failure ledger of the verification paper.

Declared inputs are cited where they enter. Nothing here
proves the superfluid bubble framework, derives any of its
open quantities, or claims a measured tie. The C19 lattice
foundation behind one declared check is Greg D. Partin's
construction (19-point cubic lattice); Partin is credited
distinctly and is not a coauthor of this project.
-/

namespace LeanPool.VerificationProtocol

public section

/-! ## Rational helpers -/

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`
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

/-- Triangle inequality for `absRat`; the workhorse behind
every error and reproducibility bound in this project. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  unfold absRat
  split <;> split <;> split <;> grind

theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_add_le x (-y)
  rw [absRat_neg] at h
  grind

/-- Reverse triangle inequality, in the form used to
lower-bound a discrepancy from below. -/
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

theorem absRat_le_iff {x r : Rat} :
    absRat x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold absRat; split <;> grind

theorem absRat_lt_iff {x r : Rat} :
    absRat x < r ↔ -r < x ∧ x < r := by
  unfold absRat; split <;> grind

/-- A square is nonnegative, stated as a self-product so no
power lemmas are needed. -/
theorem mul_self_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with h | h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ (-x) * (-x) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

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

/-- Division on the left of an inequality, positive divisor.
Lean core has the strict form; the non-strict form is proved
here once and reused everywhere. -/
theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have e : a / c * c = a := by grind
    grind
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have e : b * c * c⁻¹ = b := by grind
    have e2 : a * c⁻¹ = a / c := by grind
    grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have e : b / c * c = b := by grind
    grind
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have e : a * c * c⁻¹ = a := by grind
    have e2 : b * c⁻¹ = b / c := by grind
    grind

/-- Cancellation of a positive left factor in an
inequality. -/
theorem mul_le_cancel_left_of_pos {c a b : Rat} (hc : 0 < c)
    (h : c * a ≤ c * b) : a ≤ b := by
  rcases (Rat.le_total (a := a) (b := b)) with hle | hle
  · exact hle
  · have hlt : c * b ≤ c * a :=
      Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hc)
    have heq : c * a = c * b := by grind
    have : a = b := by
      have h2 := congrArg (fun x => x / c) heq
      have e1 : c * a / c = a := by grind
      have e2 : c * b / c = b := by grind
      grind
    grind

/-- Cross-multiplication for quotients with positive
denominators. -/
theorem div_le_div_of_pos {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.mul_pos hb hd))
    have e1 : a / b * (b * d) = a * d := by grind
    have e2 : c / d * (b * d) = c * b := by grind
    grind
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb hd)))
    have e1 : a * d * (b * d)⁻¹ = a / b := by grind
    have e2 : c * b * (b * d)⁻¹ = c / d := by grind
    grind

/-- Absolute value of an inverse. -/
theorem absRat_inv (x : Rat) :
    absRat x⁻¹ = (absRat x)⁻¹ := by
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; simp [absRat]
    · have h1 : 0 ≤ x⁻¹ :=
        Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
      rw [absRat_of_nonneg h1, absRat_of_nonneg hx]
  · have h1 : ¬ 0 ≤ x⁻¹ := by
      intro h
      have h2 : 0 < x⁻¹ := by
        by_cases he : x⁻¹ = 0
        · grind
        · grind
      have h3 : 0 < x := Rat.inv_pos.mp h2
      grind
    rw [absRat_of_neg h1, absRat_of_neg hx]
    grind

theorem absRat_div (a b : Rat) :
    absRat (a / b) = absRat a / absRat b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e, absRat_mul, absRat_inv]
  grind

/-! ## Intervals and boxes -/

/-- Membership in a closed rational interval, the hard-box
form in which declared errors enter this project. -/
@[expose] def InInterval (lo hi x : Rat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Width of an interval. -/
@[expose] def intervalWidth (lo hi : Rat) : Rat := hi - lo

/-- Midpoint of an interval. -/
@[expose] def midpoint (lo hi : Rat) : Rat := (lo + hi) / 2

/-- Radius (half-width) of an interval. -/
@[expose] def radius (lo hi : Rat) : Rat := (hi - lo) / 2

theorem intervalWidth_nonneg {lo hi : Rat} (h : lo ≤ hi) :
    0 ≤ intervalWidth lo hi := by
  unfold intervalWidth; grind

theorem radius_nonneg {lo hi : Rat} (h : lo ≤ hi) :
    0 ≤ radius lo hi := by
  unfold radius; grind

theorem intervalWidth_eq_two_radius (lo hi : Rat) :
    intervalWidth lo hi = 2 * radius lo hi := by
  unfold intervalWidth radius; grind

/-- Interval membership is exactly a midpoint-radius bound:
a hard box and a center-plus-tolerance statement are the
same information, with no widening in either direction. -/
theorem inInterval_iff_midpoint_radius (lo hi x : Rat) :
    InInterval lo hi x
      ↔ absRat (x - midpoint lo hi) ≤ radius lo hi := by
  rw [absRat_le_iff]
  unfold InInterval midpoint radius
  constructor <;> intro h <;> grind

theorem inInterval_subset {lo hi lo' hi' x : Rat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hx : InInterval lo hi x) : InInterval lo' hi' x := by
  unfold InInterval at *; grind

/-- A box is sign-decisive exactly when it lies strictly on
one side of zero. A box straddling zero decides no sign,
however narrow it is. -/
theorem sign_decisive_iff {lo hi : Rat} (_h : lo ≤ hi) :
    (0 < lo ∨ hi < 0) ↔ ¬ InInterval lo hi 0 := by
  unfold InInterval; grind

/-! ## Discrepancy and pass/fail thresholds -/

/-- Absolute discrepancy between a prediction and an
observation. -/
@[expose] def discrepancy (pred obs : Rat) : Rat :=
  absRat (obs - pred)

/-- Normalized discrepancy: discrepancy in units of the
declared uncertainty `sigma`. -/
@[expose] def zScore (pred obs sigma : Rat) : Rat :=
  discrepancy pred obs / sigma

/-- A gate passes at threshold `k` when the discrepancy is
at most `k` declared uncertainties. The threshold is part
of the test design and must be declared before the
comparison; see the critical-threshold theorem for why
choosing it afterwards decides nothing. -/
@[expose] def Passes (pred obs sigma k : Rat) : Prop :=
  discrepancy pred obs ≤ k * sigma

/-- A gate fails at threshold `k` when the discrepancy
exceeds `k` declared uncertainties. -/
@[expose] def Fails (pred obs sigma k : Rat) : Prop :=
  k * sigma < discrepancy pred obs

theorem discrepancy_nonneg (pred obs : Rat) :
    0 ≤ discrepancy pred obs :=
  absRat_nonneg _

theorem discrepancy_eq_zero_iff {pred obs : Rat} :
    discrepancy pred obs = 0 ↔ obs = pred := by
  unfold discrepancy
  rw [absRat_eq_zero_iff]
  constructor <;> intro h <;> grind

theorem discrepancy_symm (a b : Rat) :
    discrepancy a b = discrepancy b a := by
  unfold discrepancy
  have h : b - a = -(a - b) := by grind
  rw [h, absRat_neg]

/-- Discrepancies compose by the triangle inequality: going
through an intermediate value can only widen the bound.
This is the whole content of chained comparisons. -/
theorem discrepancy_triangle (a b c : Rat) :
    discrepancy a c ≤ discrepancy a b + discrepancy b c := by
  unfold discrepancy
  have h := absRat_add_le (b - a) (c - b)
  have e : b - a + (c - b) = c - a := by grind
  rw [e] at h
  grind

theorem zScore_nonneg {pred obs sigma : Rat} (hs : 0 < sigma) :
    0 ≤ zScore pred obs sigma := by
  unfold zScore
  rw [le_div_iff_of_pos hs]
  have h := discrepancy_nonneg pred obs
  grind

/-- Passing at threshold `k` is exactly `zScore ≤ k`. The
normalized and unnormalized forms of a gate decide the
same thing; neither is stronger. -/
theorem passes_iff_z_le {pred obs sigma k : Rat}
    (hs : 0 < sigma) :
    Passes pred obs sigma k ↔ zScore pred obs sigma ≤ k := by
  unfold Passes zScore
  rw [div_le_iff_of_pos hs]

theorem fails_iff_z_gt {pred obs sigma k : Rat}
    (hs : 0 < sigma) :
    Fails pred obs sigma k ↔ k < zScore pred obs sigma := by
  unfold Fails zScore
  rw [Rat.lt_div_iff hs]

theorem passes_or_fails (pred obs sigma k : Rat) :
    Passes pred obs sigma k ∨ Fails pred obs sigma k := by
  unfold Passes Fails; grind

theorem not_passes_and_fails {pred obs sigma k : Rat} :
    ¬ (Passes pred obs sigma k ∧ Fails pred obs sigma k) := by
  unfold Passes Fails; grind

/-- Raising the threshold can only turn failures into
passes, never the reverse. A threshold chosen after seeing
the discrepancy can always be raised past it; that is why
the threshold must be locked before the comparison. -/
theorem passes_mono_k {pred obs sigma k₁ k₂ : Rat}
    (hs : 0 ≤ sigma) (hk : k₁ ≤ k₂)
    (h : Passes pred obs sigma k₁) :
    Passes pred obs sigma k₂ := by
  unfold Passes at *
  have h1 : k₁ * sigma ≤ k₂ * sigma :=
    Rat.mul_le_mul_of_nonneg_right hk hs
  grind

theorem fails_antitone_k {pred obs sigma k₁ k₂ : Rat}
    (hs : 0 ≤ sigma) (hk : k₁ ≤ k₂)
    (h : Fails pred obs sigma k₂) :
    Fails pred obs sigma k₁ := by
  unfold Fails at *
  have h1 : k₁ * sigma ≤ k₂ * sigma :=
    Rat.mul_le_mul_of_nonneg_right hk hs
  grind

/-- The z-score is the exact critical threshold: the gate
passes at `k` iff `k` is at least the z-score, fails below
it, and passes with equality at it. There is no slack in
the threshold language: reporting "passes at 2 sigma" for a
2.9-sigma discrepancy is false, and reporting it for a
1.1-sigma discrepancy throws away the sharper statement
that is available. -/
theorem critical_threshold (pred obs sigma : Rat)
    (hs : 0 < sigma) :
    Passes pred obs sigma (zScore pred obs sigma)
      ∧ (∀ k : Rat, Passes pred obs sigma k
          ↔ zScore pred obs sigma ≤ k)
      ∧ (∀ k : Rat, k < zScore pred obs sigma
          → Fails pred obs sigma k) := by
  refine ⟨?_, fun k => passes_iff_z_le hs, fun k hk => ?_⟩
  · rw [passes_iff_z_le hs]; grind
  · rw [fails_iff_z_gt hs]; exact hk

/-- Shrinking the declared uncertainty at fixed discrepancy
raises the z-score: precision is what makes a gate able to
fail. A gate with a huge declared uncertainty passes
everything and therefore tests nothing. -/
theorem zScore_antitone_sigma {pred obs s₁ s₂ : Rat}
    (h1 : 0 < s₁) (h2 : s₁ ≤ s₂) :
    zScore pred obs s₂ ≤ zScore pred obs s₁ := by
  unfold zScore
  rw [div_le_iff_of_pos (by grind : (0 : Rat) < s₂)]
  have hd := discrepancy_nonneg pred obs
  have hq : 0 ≤ discrepancy pred obs / s₁ := by
    rw [le_div_iff_of_pos h1]; grind
  have h3 : discrepancy pred obs / s₁ * s₁
      ≤ discrepancy pred obs / s₁ * s₂ :=
    Rat.mul_le_mul_of_nonneg_left h2 hq
  have e : discrepancy pred obs / s₁ * s₁
      = discrepancy pred obs := by grind
  grind

/-- Common rescaling of prediction, observation, and
uncertainty leaves the verdict unchanged: units are not
evidence. -/
theorem passes_scale_invariant {pred obs sigma k c : Rat}
    (hc : 0 < c) :
    Passes (c * pred) (c * obs) (c * sigma) k
      ↔ Passes pred obs sigma k := by
  unfold Passes discrepancy
  have e : c * obs - c * pred = c * (obs - pred) := by grind
  rw [e, absRat_mul, absRat_of_nonneg (Rat.le_of_lt hc)]
  constructor
  · intro h
    have e2 : k * (c * sigma) = c * (k * sigma) := by grind
    rw [e2] at h
    exact mul_le_cancel_left_of_pos hc h
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hc)
    have e2 : k * (c * sigma) = c * (k * sigma) := by grind
    grind

/-! ## Decisive separation of error boxes -/

/-- Two center-radius boxes are disjoint, prediction box
strictly below observation box, exactly when the center gap
exceeds the sum of the radii. -/
theorem boxes_disjoint_iff {p rp o ro : Rat} :
    p + rp < o - ro ↔ rp + ro < o - p := by
  constructor <;> intro h <;> grind

/-- Decisive separation: if the boxes are disjoint then the
discrepancy exceeds the sum of the radii, so no choice of
values inside the declared boxes can reconcile prediction
and observation. This is the exact precision at which a
gate becomes able to fail. -/
theorem decisive_separation {p rp o ro : Rat}
    (h : p + rp < o - ro) :
    rp + ro < discrepancy p o
      ∧ ¬ ∃ x y : Rat, InInterval (p - rp) (p + rp) x
          ∧ InInterval (o - ro) (o + ro) y ∧ x = y := by
  constructor
  · unfold discrepancy
    have h1 : rp + ro < o - p := by grind
    have h2 : o - p ≤ absRat (o - p) := le_absRat _
    grind
  · rintro ⟨x, y, hx, hy, rfl⟩
    unfold InInterval at hx hy
    grind

/-- The converse fence: if the center gap is within the sum
of the radii, the boxes overlap and the gate cannot
decisively separate prediction from observation at the
declared precision, whatever the centers say. -/
theorem boxes_overlap_of_gap_le {p rp o ro : Rat}
    (hrp : 0 ≤ rp) (hro : 0 ≤ ro)
    (h : absRat (o - p) ≤ rp + ro) :
    ∃ x : Rat, InInterval (p - rp) (p + rp) x
      ∧ InInterval (o - ro) (o + ro) x := by
  rw [absRat_le_iff] at h
  unfold InInterval
  by_cases hcase : p + rp ≤ o + ro
  · exact ⟨p + rp, by grind, by grind⟩
  · exact ⟨o + ro, by grind, by grind⟩

/-! ## Threshold counts on a finite score list -/

/-- Number of scores strictly above a threshold: the
false-positive count of a threshold rule on a null score
list, or the detection count on a signal list. -/
@[expose] def countAbove (t : Rat) : List Rat → Nat
  | [] => 0
  | x :: xs => (if t < x then 1 else 0) + countAbove t xs

/-- Number of scores at or below a threshold. -/
@[expose] def countAtOrBelow (t : Rat) : List Rat → Nat
  | [] => 0
  | x :: xs => (if x ≤ t then 1 else 0) + countAtOrBelow t xs

theorem countAbove_le_length (t : Rat) (l : List Rat) :
    countAbove t l ≤ l.length := by
  induction l with
  | nil => simp [countAbove]
  | cons x xs ih =>
    simp only [countAbove, List.length_cons]
    split <;> omega

theorem countAtOrBelow_le_length (t : Rat) (l : List Rat) :
    countAtOrBelow t l ≤ l.length := by
  induction l with
  | nil => simp [countAtOrBelow]
  | cons x xs ih =>
    simp only [countAtOrBelow, List.length_cons]
    split <;> omega

/-- Every score is counted exactly once: above, or at or
below. There is no third outcome to hide a borderline case
in. -/
theorem countAbove_add_countAtOrBelow (t : Rat) (l : List Rat) :
    countAbove t l + countAtOrBelow t l = l.length := by
  induction l with
  | nil => simp [countAbove, countAtOrBelow]
  | cons x xs ih =>
    simp only [countAbove, countAtOrBelow, List.length_cons]
    by_cases hx : t < x
    · have hx2 : ¬ x ≤ t := by grind
      simp [hx, hx2]; omega
    · have hx2 : x ≤ t := by grind
      simp [hx, hx2]; omega

theorem countAbove_antitone {t₁ t₂ : Rat} (ht : t₁ ≤ t₂)
    (l : List Rat) :
    countAbove t₂ l ≤ countAbove t₁ l := by
  induction l with
  | nil => simp [countAbove]
  | cons x xs ih =>
    simp only [countAbove]
    by_cases hx : t₂ < x
    · have hx1 : t₁ < x := by grind
      simp [hx, hx1]; omega
    · simp [hx]
      split <;> omega

theorem countAtOrBelow_mono {t₁ t₂ : Rat} (ht : t₁ ≤ t₂)
    (l : List Rat) :
    countAtOrBelow t₁ l ≤ countAtOrBelow t₂ l := by
  induction l with
  | nil => simp [countAtOrBelow]
  | cons x xs ih =>
    simp only [countAtOrBelow]
    by_cases hx : x ≤ t₁
    · have hx2 : x ≤ t₂ := by grind
      simp [hx, hx2]; omega
    · simp [hx]
      split <;> omega

/-- The threshold tradeoff, exactly: on any finite score
list, raising the threshold weakly decreases the count
above it and weakly increases the count at or below it, and
the two counts always exhaust the list. No threshold rule
improves both error counts at once on the same list; a
claimed improvement must come from a better score, not a
better threshold. -/
theorem threshold_tradeoff (t₁ t₂ : Rat) (ht : t₁ ≤ t₂)
    (l : List Rat) :
    countAbove t₂ l ≤ countAbove t₁ l
      ∧ countAtOrBelow t₁ l ≤ countAtOrBelow t₂ l
      ∧ countAbove t₁ l + countAtOrBelow t₁ l = l.length
      ∧ countAbove t₂ l + countAtOrBelow t₂ l = l.length :=
  ⟨countAbove_antitone ht l, countAtOrBelow_mono ht l,
    countAbove_add_countAtOrBelow t₁ l,
    countAbove_add_countAtOrBelow t₂ l⟩

end

end LeanPool.VerificationProtocol
