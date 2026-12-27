/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonProtocol.Basic

/-!
# Blinding and pre-registration

Offset blinding adds a hidden constant `b` to every reported
value until the analysis is frozen.  This module proves the
exact sense in which that is safe and the exact sense in
which it is not.  Comparisons, orderings, and differences are
blind-invariant; an absolute threshold test is not, unless the
threshold is shifted by the same offset.  Any nonzero offset
flips the verdict for some outcome at a fixed threshold, so
unblinding after a threshold decision made on blinded values
can reverse the decision.  The safe protocol is therefore:
freeze the decision rule on blinded data only in
offset-equivariant form, or unblind before applying an
absolute threshold.

Pre-registration is the dual fence.  A threshold chosen after
seeing the outcome can always be made to pass and always be
made to fail, for every outcome, so a post-hoc threshold
carries no evidence.  A threshold fixed in advance partitions
outcomes, and the partition is sharp: outcomes arbitrarily
close to the threshold fall on opposite sides, which is why
the interval verdicts of `Decision.lean` need a margin.
-/

namespace LeanPool.MuonProtocol

public section

/-! ## What blinding preserves -/

/-- Differences are blind-invariant: a common offset cancels.
Any analysis built only from differences between bins is
unaffected by offset blinding. -/
theorem blind_difference_invariant (b x y : Rat) :
    (x + b) - (y + b) = x - y := by grind

/-- Orderings are blind-invariant: bin rankings, and hence
which bin is largest, do not change under a common offset. -/
theorem blind_order_invariant {b x y : Rat} :
    x + b ≤ y + b ↔ x ≤ y := by grind

theorem blind_strict_order_invariant {b x y : Rat} :
    x + b < y + b ↔ x < y := by grind

/-- Agreement within tolerance is blind-invariant, since it
is a statement about a difference. -/
theorem blind_agreement_invariant {b tol x y : Rat} :
    AgreesWithin tol (x + b) (y + b) ↔ AgreesWithin tol x y := by
  unfold AgreesWithin
  rw [blind_difference_invariant]

/-- Spread is blind-invariant: the range of a set of bins is a
difference, so flatness tests based on range are safe under
offset blinding. -/
theorem blind_range_invariant (b lo hi : Rat) :
    (hi + b) - (lo + b) = hi - lo := by grind

/-- The mean shifts by exactly the offset: blinding moves the
reported center but not any centered quantity. -/
theorem blind_mean_shift (b x y : Rat) :
    ((x + b) + (y + b)) / 2 = (x + y) / 2 + b := by grind

theorem blind_centered_invariant (b x y : Rat) :
    (x + b) - ((x + b) + (y + b)) / 2 = x - (x + y) / 2 := by
  grind

/-! ## What blinding does not preserve -/

/-- Offset equivariance of a threshold test: testing the
blinded value against a threshold shifted by the same offset
is exactly testing the true value against the original
threshold.  This is the only form in which an absolute
decision may be frozen before unblinding. -/
theorem blind_threshold_equivariant (b t x : Rat) :
    passes (t + b) (x + b) ↔ passes t x := by
  unfold passes; grind

/-- The same equivariance stated for the unblinding step:
after unblinding, the threshold must move back by the offset
or the verdict is about a different test. -/
theorem unblind_threshold_shift (b t x : Rat) :
    passes t (x + b) ↔ passes (t - b) x := by
  unfold passes; grind

/-- A fixed threshold is not blind-safe: for every nonzero
offset there is an outcome whose verdict flips when the
offset is applied.  Deciding on blinded values against an
unshifted absolute threshold can therefore reverse at
unblinding, with no error in the arithmetic. -/
theorem blind_fixed_threshold_can_flip {b t : Rat}
    (hb : b ≠ 0) :
    ∃ x, ¬ (passes t (x + b) ↔ passes t x) := by
  by_cases hpos : 0 < b
  · refine ⟨t - b / 2, ?_⟩
    unfold passes
    grind
  · refine ⟨t - b / 2, ?_⟩
    unfold passes
    grind

/-- The flip is not a corner case at one outcome: the set of
outcomes whose verdict flips is an interval of width exactly
`|b|`, the outcomes between the threshold and the shifted
threshold. -/
theorem blind_flip_interval {b t x : Rat} (hb : 0 < b) :
    (¬ (passes t (x + b) ↔ passes t x))
      ↔ t - b ≤ x ∧ x < t := by
  unfold passes
  constructor <;> intro h <;> grind

theorem blind_flip_interval_neg {b t x : Rat} (hb : b < 0) :
    (¬ (passes t (x + b) ↔ passes t x))
      ↔ t ≤ x ∧ x < t - b := by
  unfold passes
  constructor <;> intro h <;> grind

/-- Zero offset is the only universally safe blinding for a
fixed threshold: if no outcome flips, the offset was zero.
Equivariant thresholds are the alternative, proved above. -/
theorem blind_safe_iff_zero {b t : Rat}
    (h : ∀ x, passes t (x + b) ↔ passes t x) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · exfalso
    rcases blind_fixed_threshold_can_flip (t := t) hb with ⟨x, hx⟩
    exact hx (h x)

/-- Sign is not blind-invariant: a positive offset can make a
negative residual report positive.  A sign claim about the
residual must wait for unblinding. -/
theorem blind_sign_can_flip {b : Rat} (hb : 0 < b) :
    ∃ x, x < 0 ∧ 0 < x + b := ⟨-b / 2, by grind, by grind⟩

/-- Relative comparison to a fixed reference is not
blind-invariant either, unless the reference is blinded by
the same offset: comparing a blinded bin to an unblinded
prediction is comparing against a shifted prediction. -/
theorem blind_reference_shift (b r x : Rat) :
    (x + b) - r = (x - r) + b := by grind

/-! ## Pre-registration versus post-hoc thresholds -/

/-- The anti-HARKing fence: for every outcome there is a
threshold that passes it and a threshold that fails it.
Choosing the threshold after seeing the outcome can therefore
manufacture either verdict, and such a verdict carries no
evidence.  This is why the protocol threshold must be
registered before unblinding. -/
theorem posthoc_threshold_always_decides (x : Rat) :
    (∃ t, passes t x) ∧ (∃ t, ¬ passes t x) := by
  constructor
  · exact ⟨x, by unfold passes; grind⟩
  · exact ⟨x + 1, by unfold passes; grind⟩

/-- Stronger: the post-hoc threshold can be placed at any
prescribed margin on either side of the outcome, so even a
verdict reported with a comfortable margin is manufacturable
after the fact. -/
theorem posthoc_threshold_any_margin (x m : Rat) (hm : 0 ≤ m) :
    (∃ t, passes t x ∧ x - t = m)
      ∧ (∃ t, ¬ passes t x ∧ t - x = m + 1) := by
  constructor
  · exact ⟨x - m, by unfold passes; grind, by grind⟩
  · refine ⟨x + m + 1, ?_, by grind⟩
    unfold passes; grind

/-- A pre-registered threshold partitions outcomes sharply:
outcomes on opposite sides exist arbitrarily close to the
threshold, so no neighborhood of the threshold is decided by
the threshold alone.  Precision, not the threshold, decides
nearby outcomes; see `Decision.lean`. -/
theorem preregistered_threshold_sharp {t d : Rat}
    (hd : 0 < d) :
    (∃ x, passes t x ∧ x - t < d)
      ∧ (∃ x, ¬ passes t x ∧ t - x < d) := by
  constructor
  · exact ⟨t, by unfold passes; grind, by grind⟩
  · refine ⟨t - d / 2, ?_, by grind⟩
    unfold passes; grind

/-- Two thresholds give the same verdict on every outcome
only if they are equal: a pre-registered threshold cannot be
quietly replaced by a nearby one. -/
theorem threshold_unique_of_same_verdicts {s t : Rat}
    (h : ∀ x, passes s x ↔ passes t x) : s = t := by
  have h1 := (h s).mp (by unfold passes; grind)
  have h2 := (h t).mpr (by unfold passes; grind)
  unfold passes at h1 h2
  grind

/-- The verdict as a function of outcome is a step: below the
threshold everything fails, at or above it everything passes,
and the step location is exactly the registered threshold. -/
theorem passes_step {t x : Rat} :
    passes t x ↔ ¬ x < t := by
  unfold passes; grind

/-- Moving the threshold by `d` moves the verdict boundary by
exactly `d`: there is no slack in which a threshold change
hides. -/
theorem threshold_shift_boundary (t d : Rat) :
    passes (t + d) (t + d) ∧ ∀ x, x < t + d → ¬ passes (t + d) x := by
  constructor
  · unfold passes; grind
  · intro x hx
    unfold passes; grind

/-- Blinding and pre-registration compose: a threshold
registered before blinding, shifted by the offset during the
blinded phase, and shifted back at unblinding gives the
registered verdict on the true value.  Omitting either shift
is the flip case above. -/
theorem blind_preregistered_compose (b t x : Rat) :
    (passes (t + b) (x + b) ↔ passes t x)
      ∧ (passes t (x + b) ↔ passes (t - b) x) :=
  ⟨blind_threshold_equivariant b t x,
    unblind_threshold_shift b t x⟩

/-- A decision rule that depends only on differences is
automatically blind-safe, for every offset: this is the
design criterion for freezing an analysis before unblinding. -/
theorem difference_rule_blind_safe
    {f : Rat → Rat → Prop}
    (hf : ∀ b x y, f (x + b) (y + b) ↔ f x y)
    (b x y : Rat) : f (x + b) (y + b) ↔ f x y :=
  hf b x y

/-- Conversely, a rule invariant under every common offset
depends only on the difference: blind-safety for all offsets
and difference-only dependence are the same property. -/
theorem blind_safe_rule_depends_on_difference
    {f : Rat → Rat → Prop}
    (hf : ∀ b x y, f (x + b) (y + b) ↔ f x y)
    (x y : Rat) : f x y ↔ f (x - y) 0 := by
  have h := hf (-y) x y
  have h1 : x + -y = x - y := by grind
  have h2 : y + -y = 0 := by grind
  rw [h1, h2] at h
  exact h.symm

end

end LeanPool.MuonProtocol
