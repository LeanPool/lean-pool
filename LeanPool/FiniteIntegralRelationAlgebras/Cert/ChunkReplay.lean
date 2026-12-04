/-
Copyright (c) 2026 Chris Henson and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson, Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Cert.Elim

/-! # Splitting weighted orbit certificate checks -/

@[expose] public section

namespace RACert

/-- Replay the two halves independently, with the final accumulator of the prefix
as the initial accumulator of the suffix. Both halves consume evidence in lockstep
with the representatives, and missing evidence continues to mean evaluation. -/
theorem Problem.sumEvE_split {P : Problem} {b m : ℕ} {qt : QTree} {ow : List QTree}
    {flat : List (ℕ × ℕ × ℕ)} (cut : ℕ) {segment : List (ℕ × ℕ)} {evidence : List ℕ}
    {acc middle total : ℕ}
    (prefixCheck :
      P.sumEvE b m qt ow flat (segment.take cut) (evidence.take cut) acc middle = true)
    (suffixCheck :
      P.sumEvE b m qt ow flat (segment.drop cut) (evidence.drop cut) middle total = true) :
    P.sumEvE b m qt ow flat segment evidence acc total = true := by
  induction cut generalizing segment evidence acc with
  | zero =>
    have equal : acc = middle := Nat.beq_eq.mp prefixCheck
    simpa only [List.drop_zero, equal] using suffixCheck
  | succ cut ih =>
    cases segment with
    | nil =>
      have equal : acc = middle := Nat.beq_eq.mp (by simpa only [List.take_nil, Problem.sumEvE]
        using prefixCheck)
      simpa only [List.drop_nil, equal, Problem.sumEvE] using suffixCheck
    | cons entry rest =>
      cases evidence with
      | nil =>
        simp only [List.take_succ_cons, List.take_nil, Problem.sumEvE, Bool.and_eq_true,
          forceL_eq] at prefixCheck
        rw [Problem.sumEvE, Bool.and_eq_true, forceL_eq]
        exact ⟨prefixCheck.1, ih (segment := rest) (evidence := [])
          (by simpa only [List.take_nil] using prefixCheck.2)
          (by simpa only [List.drop_succ_cons, List.drop_nil] using suffixCheck)⟩
      | cons code evidence =>
        cases code with
        | zero =>
          simp only [List.take_succ_cons, Problem.sumEvE, Bool.and_eq_true,
            forceL_eq] at prefixCheck
          rw [Problem.sumEvE, Bool.and_eq_true, forceL_eq]
          exact ⟨prefixCheck.1, ih prefixCheck.2 suffixCheck⟩
        | succ index =>
          simp only [List.take_succ_cons, Problem.sumEvE, Bool.and_eq_true] at prefixCheck
          rw [Problem.sumEvE, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨prefixCheck.1, prefixCheck.2.1, prefixCheck.2.2.1,
            ih prefixCheck.2.2.2 suffixCheck⟩

/-- Supply the split proof as the decision procedure for the original check. This lets
`decide +kernel` preserve the generated proof declaration used by the subtype certificate. -/
def Problem.decideSumEvESplit {P : Problem} {b m : ℕ} {qt : QTree} {ow : List QTree}
    {flat : List (ℕ × ℕ × ℕ)} (cut : ℕ) {segment : List (ℕ × ℕ)} {evidence : List ℕ}
    {acc middle total : ℕ}
    (prefixCheck :
      P.sumEvE b m qt ow flat (segment.take cut) (evidence.take cut) acc middle = true)
    (suffixCheck :
      P.sumEvE b m qt ow flat (segment.drop cut) (evidence.drop cut) middle total = true) :
    Decidable (P.sumEvE b m qt ow flat segment evidence acc total = true) :=
  isTrue (P.sumEvE_split cut prefixCheck suffixCheck)

end RACert
