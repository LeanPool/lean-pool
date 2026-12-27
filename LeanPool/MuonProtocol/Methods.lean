/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonProtocol.Blinding
public import LeanPool.MuonProtocol.Decision
public import LeanPool.MuonProtocol.ErrorBudget

/-!
# HVP method comparison, bin agreement, and reporting

Choosing between the lattice and dispersive HVP methods by
closeness to experiment is a midpoint rule: the verdict flips
exactly when the experimental value crosses the midpoint of
the two predictions, and at the midpoint the methods tie.
With uncertainties, the choice is robust exactly when the
method intervals are disjoint, equivalently when the gap
exceeds the sum of radii.  At the declared gap 223, radii of
63 on both sides still separate, with 97 to spare; that
statement is conditional arithmetic on declared rounded
inputs, not a claim about which method is correct.  The
declared direction is qualified: adopting the lattice value
shifted the total prediction up by the declared 223, so the
dispersive residual would be `38 + 223 = 261`, farther from
zero than the lattice residual 38.  The rounded HVP values
themselves differ by only 86; the companion MuonAnomaly
project audits that gap, and it is not re-derived here.

For time bins, agreement within tolerance is not transitive:
a chain of pairwise-agreeing bins can drift without bound as
the chain lengthens, at exactly `n * tol` over `n` steps.
Repeatability must therefore be judged against a fixed
reference, not bin-to-bin.  Reporting only the largest bin
inflates the mean by exactly half the two-bin range, and
averaging opposite-phase bins cancels the signal at any
amplitude: bin width and reporting rules are part of the
protocol, not presentation choices.
-/

namespace LeanPool.MuonProtocol

public section

/-! ## The midpoint rule for method choice -/

theorem absRat_sq (x : Rat) :
    absRat x * absRat x = x * x := by
  unfold absRat
  split <;> grind

/-- Closeness comparison by squares: for nonnegative
distances, comparing distances is comparing squared
distances. -/
theorem absRat_lt_absRat_iff_sq {x y : Rat} :
    absRat x < absRat y ↔ x * x < y * y := by
  constructor
  · intro h
    have hsq : absRat x * absRat x < absRat y * absRat y :=
      sq_lt_sq_of_nonneg (absRat_nonneg x) h
    rwa [absRat_sq, absRat_sq] at hsq
  · intro h
    by_cases hlt : absRat x < absRat y
    · exact hlt
    · exfalso
      have hsq : absRat y * absRat y ≤ absRat x * absRat x :=
        sq_le_sq_of_nonneg (absRat_nonneg y) (by grind)
      rw [absRat_sq, absRat_sq] at hsq
      grind

/-- The midpoint rule: for two method predictions `a < b`,
the experimental value `x` is strictly closer to `a` if and
only if `x` lies below the midpoint.  Method choice by
closeness is therefore a threshold test at the midpoint, and
every blinding and pre-registration result in this project
applies to it. -/
theorem closer_method_midpoint_iff {a b x : Rat}
    (hab : a < b) :
    absRat (x - a) < absRat (x - b) ↔ x < (a + b) / 2 := by
  rw [absRat_lt_absRat_iff_sq]
  constructor <;> intro h
  · by_cases hx : x < (a + b) / 2
    · exact hx
    · exfalso
      have h1 : (2 : Rat) * x ≥ a + b := by grind
      have h2 : (b - a) * (2 * x) ≥ (b - a) * (a + b) :=
        Rat.mul_le_mul_of_nonneg_left h1 (by grind)
      grind
  · have h1 : (2 : Rat) * x < a + b := by grind
    have h2 : (b - a) * (2 * x) < (b - a) * (a + b) :=
      Rat.mul_lt_mul_of_pos_left h1 (by grind)
    grind

/-- At the midpoint the methods tie exactly: closeness
cannot choose, and any tie-break is a convention that must be
registered in advance, not a result. -/
theorem method_tie_at_midpoint {a b : Rat} :
    absRat ((a + b) / 2 - a) = absRat ((a + b) / 2 - b) := by
  have h1 : (a + b) / 2 - a = (b - a) / 2 := by grind
  have h2 : (a + b) / 2 - b = -((b - a) / 2) := by grind
  rw [h1, h2, absRat_neg]

/-- The closeness margin is at most the method gap: the
difference of distances to the two predictions never exceeds
the separation of the predictions, so a margin larger than
the gap in a report is an arithmetic error. -/
theorem closeness_margin_le_gap (a b x : Rat) :
    absRat (absRat (x - a) - absRat (x - b)) ≤ absRat (a - b) := by
  have h1 : absRat (x - a) - absRat (x - b) ≤ absRat (a - b) := by
    have h := absRat_sub_absRat_le (x - a) (x - b)
    have he : (x - a) - (x - b) = b - a := by grind
    rw [he] at h
    have hneg : absRat (b - a) = absRat (a - b) := by
      have : b - a = -(a - b) := by grind
      rw [this, absRat_neg]
    grind
  have h2 : absRat (x - b) - absRat (x - a) ≤ absRat (a - b) := by
    have h := absRat_sub_absRat_le (x - b) (x - a)
    have he : (x - b) - (x - a) = a - b := by grind
    rw [he] at h
    grind
  rw [absRat_le_iff]
  constructor <;> grind

/-- Outside the interval between the predictions, the margin
equals the full gap: an experimental value beyond both
predictions favors the nearer one by exactly the separation,
no more. -/
theorem closeness_margin_outside {a b x : Rat}
    (hab : a ≤ b) (hx : b ≤ x) :
    absRat (x - a) - absRat (x - b) = b - a := by
  rw [absRat_of_nonneg (by grind), absRat_of_nonneg (by grind)]
  grind

/-! ## Robust method choice under uncertainty -/

/-- Robust separation of two method intervals: with centers
`a < b` and radii `ra, rb`, the intervals are disjoint with
a gap if and only if the center gap exceeds the sum of
radii.  This is the exact condition under which a method
choice survives the stated uncertainties. -/
theorem robust_method_decision_iff {a b ra rb : Rat}
    (_hab : a < b) :
    (∃ t, DecidesBelow (a - ra) (a + ra) t
        ∧ DecidesAbove (b - rb) (b + rb) t)
      ↔ ra + rb < b - a := by
  rw [threshold_separates_iff_gap]
  constructor <;> intro h <;> grind

/-- When the gap does not exceed the sum of radii, the
intervals overlap or touch and no threshold separates the
methods: the comparison is inconclusive at that precision,
whatever decision rule was registered. -/
theorem method_choice_inconclusive_of_overlap
    {a b ra rb : Rat} (hab : a < b) (h : b - a ≤ ra + rb) :
    ¬ ∃ t, DecidesBelow (a - ra) (a + ra) t
        ∧ DecidesAbove (b - rb) (b + rb) t := by
  rw [robust_method_decision_iff hab]
  grind

/-- Equal radii: separation holds exactly when each radius is
below half the gap.  The precision target for a robust
method decision is half the gap, stated strictly. -/
theorem robust_equal_radii_iff {a b r : Rat} (hab : a < b) :
    (∃ t, DecidesBelow (a - r) (a + r) t
        ∧ DecidesAbove (b - r) (b + r) t)
      ↔ r < (b - a) / 2 := by
  rw [robust_method_decision_iff hab]
  constructor <;> intro h <;> grind

/-! ## The declared method comparison -/

/-- Declared dispersive residual under the declared direction:
adopting the lattice value shifted the total prediction up by
223, so against the dispersive prediction the residual would
be `38 + 223 = 261`.  Qualified: this uses the declared
total-prediction shift, not the 86 difference of the rounded
HVP values. -/
@[expose] def dispersiveResidual : Rat := residual + methodGap

theorem dispersiveResidual_evaluated :
    dispersiveResidual = 261 := by
  unfold dispersiveResidual residual methodGap; grind

/-- On declared central values the lattice residual is closer
to zero than the dispersive residual, by 223.  This is
arithmetic on declared rounded inputs; it does not establish
which HVP method is correct. -/
theorem declared_lattice_residual_closer :
    absRat residual < absRat dispersiveResidual
      ∧ absRat dispersiveResidual - absRat residual = 223 := by
  unfold dispersiveResidual residual methodGap absRat
  split <;> split <;> grind

/-- Conditional robustness at declared numbers: if both
residuals carried radius 63, the intervals `[-25, 101]` and
`[198, 324]` would separate with gap 97, since
`63 + 63 = 126 < 223`.  The equal-radius assumption is a
hypothesis of the statement, not a declared input. -/
theorem declared_method_intervals_separate :
    ∃ t, DecidesBelow (residual - residualErr)
        (residual + residualErr) t
      ∧ DecidesAbove (dispersiveResidual - residualErr)
          (dispersiveResidual + residualErr) t := by
  refine ⟨149, ?_, ?_⟩
  · unfold DecidesBelow residual residualErr; grind
  · unfold DecidesAbove dispersiveResidual residual
      residualErr methodGap; grind

theorem declared_separation_gap :
    (dispersiveResidual - residualErr)
        - (residual + residualErr) = 97
      ∧ residualErr + residualErr < methodGap := by
  unfold dispersiveResidual residual residualErr methodGap
  constructor <;> grind

/-- The HVP values themselves, for scale: the rounded lattice
and dispersive HVP contributions differ by 86, less than half
the declared total-prediction gap 223.  Any protocol that
treats the two numbers as the same separation misstates the
decision margin by more than a factor of two. -/
theorem declared_hvp_difference_scale :
    hvpLattice - hvpDispersive = 86
      ∧ 2 * (hvpLattice - hvpDispersive) < methodGap := by
  unfold hvpLattice hvpDispersive methodGap
  constructor <;> grind

/-! ## Tolerance agreement across bins -/

/-- Agreement within tolerance is not transitive: at any
positive tolerance, bins at `0`, `tol`, and `2 * tol` agree
pairwise with their neighbors while the ends disagree.
Bin-to-bin agreement therefore cannot certify a repeating
pattern; agreement must be judged against a fixed reference. -/
theorem tolerance_agreement_not_transitive {tol : Rat}
    (htol : 0 < tol) :
    AgreesWithin tol 0 tol
      ∧ AgreesWithin tol tol (2 * tol)
      ∧ ¬ AgreesWithin tol 0 (2 * tol) := by
  unfold AgreesWithin absRat
  refine ⟨?_, ?_, ?_⟩ <;> split <;> grind

/-- Two steps of tolerance agreement give agreement within
twice the tolerance, and the factor two is sharp by the
counterexample above. -/
theorem agreesWithin_two_steps {tol x y z : Rat}
    (h1 : AgreesWithin tol x y) (h2 : AgreesWithin tol y z) :
    AgreesWithin (2 * tol) x z := by
  unfold AgreesWithin at *
  have h := absRat_add_le (x - y) (y - z)
  have he : (x - y) + (y - z) = x - z := by grind
  rw [he] at h
  grind

/-- Agreement against a fixed reference is the sound form:
two bins each agreeing with a reference within `tol` agree
with each other within `2 * tol`, with no chain drift. -/
theorem agreesWithin_reference {tol r x y : Rat}
    (hx : AgreesWithin tol x r) (hy : AgreesWithin tol y r) :
    AgreesWithin (2 * tol) x y := by
  have hy' : AgreesWithin tol r y := agreesWithin_symm hy
  exact agreesWithin_two_steps hx hy'

/-- Chain drift over `n` steps is at most `n * tol`, by
induction: a long chain of locally agreeing bins can wander
arbitrarily far from its start while every step passes the
agreement test.  The bound is the protocol's warning label
for sequential bin comparisons. -/
theorem agreesWithin_chain {tol : Rat} (_htol : 0 ≤ tol)
    (f : Nat → Rat) :
    ∀ n : Nat, (∀ i : Nat, i < n →
        AgreesWithin tol (f i) (f (i + 1))) →
      AgreesWithin (n * tol) (f 0) (f n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
    exact agreesWithin_refl (by grind)
  | succ k ih =>
    intro hstep
    have hprev : AgreesWithin (k * tol) (f 0) (f k) :=
      ih (fun i hi => hstep i (by omega))
    have hlast : AgreesWithin tol (f k) (f (k + 1)) :=
      hstep k (by omega)
    unfold AgreesWithin at *
    have h := absRat_add_le (f 0 - f k) (f k - f (k + 1))
    have he : (f 0 - f k) + (f k - f (k + 1))
        = f 0 - f (k + 1) := by grind
    rw [he] at h
    have hcast : ((k + 1 : Nat) : Rat) * tol
        = k * tol + tol := by
      push_cast
      grind
    rw [hcast]
    grind

/-! ## Reporting rules and bin averaging -/

/-- The larger of two bin values, defined directly so the
reporting theorems need no order-instance lemmas. -/
@[expose] def largerOf (x y : Rat) : Rat :=
  if y ≤ x then x else y

theorem largerOf_ge_left (x y : Rat) : x ≤ largerOf x y := by
  unfold largerOf; split <;> grind

theorem largerOf_ge_right (x y : Rat) : y ≤ largerOf x y := by
  unfold largerOf; split <;> grind

theorem largerOf_eq_left_or_right (x y : Rat) :
    largerOf x y = x ∨ largerOf x y = y := by
  unfold largerOf; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The larger of two bins is at least their mean: some bin
always looks at least as good as the average, so selecting
the best bin after the fact inflates the reported signal by
construction. -/
theorem max_bin_ge_mean (x y : Rat) :
    (x + y) / 2 ≤ largerOf x y := by
  have h1 := largerOf_ge_left x y
  have h2 := largerOf_ge_right x y
  grind

/-- The inflation is exact for two bins: reporting the larger
bin instead of the mean overstates by half the range.  Equal
weight for null bins, as the protocol states, is the rule
that removes exactly this term. -/
theorem max_bin_inflation_exact (x y : Rat) :
    largerOf x y - (x + y) / 2 = absRat (x - y) / 2 := by
  unfold largerOf absRat
  split <;> split <;> grind

/-- Dilution by a null bin: one signal bin and one null bin
average to half the signal.  Including null bins at equal
weight halves a single-bin signal; excluding them doubles
the reported mean.  The reporting rule changes the number by
a known factor, so it must be registered. -/
theorem null_bin_dilution (s : Rat) :
    (s + 0) / 2 = s / 2 ∧ s = 2 * ((s + 0) / 2) := by
  constructor <;> grind

/-- Opposite-phase bins cancel at any amplitude: averaging a
bin with its phase-reversed partner gives zero whatever the
signal size.  A bin wider than the oscillation's half period
can therefore hide a signal of any amplitude, and a flat
binned series bounds only the bin-averaged signal. -/
theorem opposite_phase_bins_cancel (x : Rat) :
    (x + (-x)) / 2 = 0 := by grind

/-- The bin mean is bounded by the largest bin magnitude:
averaging cannot create amplitude, only dilute or cancel it.
A binned signal larger than every bin is an arithmetic
error. -/
theorem bin_mean_bounded {x y a : Rat}
    (hx : absRat x ≤ a) (hy : absRat y ≤ a) :
    absRat ((x + y) / 2) ≤ a := by
  have h := absRat_add_le x y
  have h2 : absRat ((x + y) / 2) = absRat (x + y) / 2 := by
    have he : (x + y) / 2 = (x + y) * (1 / 2) := by grind
    rw [he, absRat_mul]
    unfold absRat
    split <;> grind
  rw [h2]
  grind

/-- Phase comparison across bins has the same drift structure
as amplitude: phases agreeing step by step within `tol` can
end `n * tol` apart.  Stated once for the abstract quantity;
it applies to phase and amplitude alike because both are
compared by tolerance agreement. -/
theorem phase_chain_drift {tol : Rat} (htol : 0 ≤ tol)
    (phase : Nat → Rat) (n : Nat)
    (hstep : ∀ i : Nat, i < n →
      AgreesWithin tol (phase i) (phase (i + 1))) :
    AgreesWithin (n * tol) (phase 0) (phase n) :=
  agreesWithin_chain htol phase n hstep

/-! ## Capstone -/

/-- Capstone: what the declared protocol can and cannot
decide, collected.  The declared residual interval straddles
zero; a fixed threshold under nonzero blinding can flip;
a post-hoc threshold always manufactures a verdict; three
sigma at the declared signal size needs at least 36 bins
even at the top of the range and at least 100 at the bottom;
experimental improvement alone cannot decide the residual;
and the declared method intervals separate at radius 63
under the stated equal-radius hypothesis.  Candidate model
only: no detection, no derived coupling, and no claim about
which HVP method is correct is proved. -/
theorem capstone_protocol_decision_limits :
    (Straddles (residual - residualErr)
        (residual + residualErr) 0)
      ∧ (∀ b t : Rat, b ≠ 0 →
          ∃ x, ¬ (passes t (x + b) ↔ passes t x))
      ∧ (∀ x : Rat, (∃ t, passes t x) ∧ (∃ t, ¬ passes t x))
      ∧ (∀ n : Nat, ∀ z : Rat, z ≤ signalHi → 0 ≤ z →
          9 ≤ combinedSq n z → 36 ≤ n)
      ∧ (∀ n : Nat, ∀ z : Rat, z ≤ signalLo → 0 ≤ z →
          9 ≤ combinedSq n z → 100 ≤ n)
      ∧ (∀ e : Rat, 0 ≤ e → 38 * 38 < totalSq latticeErr e 0)
      ∧ (∃ t, DecidesBelow (residual - residualErr)
            (residual + residualErr) t
          ∧ DecidesAbove (dispersiveResidual - residualErr)
              (dispersiveResidual + residualErr) t) := by
  refine ⟨declared_residual_straddles_zero.1, ?_, ?_, ?_, ?_,
    experimental_improvement_cannot_decide,
    declared_method_intervals_separate⟩
  · intro b t hb
    exact blind_fixed_threshold_can_flip hb
  · intro x
    exact posthoc_threshold_always_decides x
  · intro n z hz hz0 h
    exact bins_needed_at_signal_top hz hz0 h
  · intro n z hz hz0 h
    exact bins_needed_at_signal_bottom hz hz0 h

end

end LeanPool.MuonProtocol
