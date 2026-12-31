/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFour
public import LeanPool.SignedSwitchChoices.TraceCounterFive
public import LeanPool.SignedSwitchChoices.TraceCounterSmall

/-!
# Two sharp counterexamples concerning the proof of Lemma 6

Bereg and Ito, Transforming Graphs with the Same Graphic Sequence,
Journal of Information Processing 25 (2017), 627–633, DOI
10.2197/ipsjjip.25.627. The four-vertex example concerns the extra
gain claimed near the end of Case 1 on page 628. The five-vertex
example concerns replacing the maximum on page 627 by the minimum
suggested on page 628, while retaining the closed-trail convention.

Both switches satisfy equation (1) with the maximum reading. The
universal validity of that reading on larger graphs is outside the
scope of these certificates.
-/

@[expose] public section
namespace TraceCounter

open Four in
/-- A legal red-red to white-white switch. The inserted edges belong
to one trail for every partition. The maximum stays at one. -/
theorem fourCertificate :
    Instance G G' H 0 1 2 3 ∧ Checks G G' H ∧ RedWhite G H 0 1 2 3 ∧
    edge (n := 4) 0 2 ∈ red G' H ∧ edge (n := 4) 1 3 ∈ red G' H ∧
    Maximum G H 1 ∧ Maximum G' H 1 ∧
    (∀ P, Partition G' H P → P.length = 1 ∧ Together P (edge 0 2) (edge 1 3)) ∧
    (∀ p q, Maximum G H p → Maximum G' H q → p = q ∧ ¬ (q+1 ≤ p)) ∧
    MaxStep G G' H :=
  ⟨legal, degrees, colours.1, colours.2.1, colours.2.2, oldExtrema.2, newExtrema.2,
    sameTrail, gainFails, maximumStep⟩

open Five in
/-- The minimum counts are one and one, the maximum counts two and one.
The two choices have different consequences for the same legal step. -/
theorem fiveCertificate :
    Instance G G' H 0 1 2 3 ∧ Checks G G' H ∧
    Minimum G H 1 ∧ Maximum G H 2 ∧ Minimum G' H 1 ∧ Maximum G' H 1 ∧
    (∀ p q, Minimum G H p → Minimum G' H q →
      potential G H p - potential G' H q = 2 ∧ ¬ Step G G' H p q) ∧
    (∀ p q, Maximum G H p → Maximum G' H q →
      potential G H p - potential G' H q = 1 ∧ Step G G' H p q) ∧
    ¬ MinStep G G' H ∧ MaxStep G G' H :=
  ⟨legal, degrees, oldExtrema.1, oldExtrema.2, newExtrema.1, newExtrema.2,
    minimumDrop, maximumDrop, minimumFails, maximumStep⟩

/-- Smallest orders for the two distinct failures. The lower bounds
are proved for arbitrary vertex-labelled graphs at smaller orders. -/
theorem sharp :
    (¬ GainClaim 4) ∧ (∀ n, n < 4 → GainClaim n) ∧
    (¬ MinimumClaim 5) ∧ (∀ n, n < 5 → MinimumClaim n) :=
  ⟨Four.refuteGain, fun _ h => gainBelowFour h,
    Five.refuteMinimum, fun _ h => minimumBelowFive h⟩

end TraceCounter
