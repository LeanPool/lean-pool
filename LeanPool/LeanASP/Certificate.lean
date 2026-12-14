/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.LoopFormulas

/-!
# Certificates for stability, and the `asp_check` tactic

`decide` proves `IsStableModel P I` by recomputing the least model of the
reduct inside the kernel. A *certificate* replaces that search with a witness
anyone can check in one linear pass: the list of rules, in derivation order,
that produce `I` from nothing.

* `checkDeriv` — the checker: each rule of the certificate belongs to `P`,
  fires under `I`, and has its positive body already derived; at the end
  everything in `I` has been derived.
* `derivation_sound`, `stable_of_derivation` — a passing certificate plus
  classical modelhood is stability.
* `buildDeriv` — produces the certificate by running the derivation.
* `asp_check` — the tactic: build, check, done. Everything it produces is
  ordinary `Decidable` evaluation, so the proof is kernel-checked; nothing
  here uses `native_decide`.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## The checker. -/

/-- `checkDeriv P I d acc` — `d` derives the rest of `I` from `acc`. -/
def checkDeriv (P : Program α) (I : Interp α) : List (Rule α) → Interp α → Bool
  | [], acc => I.all (· ∈ acc)
  | r :: rs, acc =>
      decide (r ∈ P) && decide (r.fires I) && r.pos.all (· ∈ acc) &&
        checkDeriv P I rs (r.head :: acc)

/-- Everything a passing certificate derives really is in the least model of
    the reduct. -/
theorem derivation_sound (P : Program α) (I : Interp α) :
    ∀ (d : List (Rule α)) (acc : Interp α),
      (∀ x ∈ acc, x ∈ leastModel (reduct P I)) →
      checkDeriv P I d acc = true →
      ∀ x ∈ I, x ∈ leastModel (reduct P I) := by
  intro d
  induction d with
  | nil =>
      intro acc hacc hchk x hx
      have := (List.all_eq_true.mp hchk) x hx
      exact hacc x (by simpa using this)
  | cons r rs ih =>
      intro acc hacc hchk
      rw [checkDeriv, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hrP, hfires⟩, hpos⟩, hrest⟩ := hchk
      have hposL : ∀ p ∈ r.pos, p ∈ leastModel (reduct P I) := by
        intro p hp
        have := (List.all_eq_true.mp hpos) p hp
        exact hacc p (by simpa using this)
      have hhead : r.head ∈ leastModel (reduct P I) :=
        leastModel_is_model (reduct P I) { r with neg := [] }
          ((mem_reduct_iff P I _).mpr ⟨r, of_decide_eq_true hrP,
            (of_decide_eq_true hfires).2, rfl⟩)
          ⟨hposL, fun n hn => by cases hn⟩
      refine ih (r.head :: acc) ?_ hrest
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hhead
      · exact hacc y hy'

/-- **Certificate soundness.** A classical model with a passing derivation
    certificate is a stable model. -/
theorem stable_of_derivation {P : Program α} {I : Interp α} (hM : Models P I)
    (d : List (Rule α)) (h : checkDeriv P I d [] = true) : IsStableModel P I :=
  (equiv_iff I (leastModel (reduct P I))).mpr
    ⟨derivation_sound P I d [] (fun x hx => by cases hx) h,
     leastModel_subset_model_positive ((models_iff_models_reduct P I).mp hM)
       (reduct_isPositive P I)⟩

/-! ## Producing the certificate. -/

/-- Rules that fire under `I`, are supported by `acc`, and derive something
    new. -/
def derivStep (P : Program α) (I : Interp α) (acc : Interp α) : List (Rule α) :=
  P.filter fun r => decide (r.fires I) && r.pos.all (· ∈ acc) && decide (r.head ∉ acc)

/-- Run the derivation, recording the rules used, round by round. -/
def buildDeriv (P : Program α) (I : Interp α) : Nat → Interp α → List (Rule α)
  | 0, _ => []
  | n + 1, acc =>
      let rs := derivStep P I acc
      if rs.isEmpty then [] else rs ++ buildDeriv P I n (acc ++ rs.map (·.head))

/-- The certificate for `P`, `I`: one round per derivation level. -/
def certificate (P : Program α) (I : Interp α) : List (Rule α) :=
  buildDeriv P I (P.length + 1) []

theorem stable_of_certificate {P : Program α} {I : Interp α} (hM : Models P I)
    (h : checkDeriv P I (certificate P I) [] = true) : IsStableModel P I :=
  stable_of_derivation hM _ h

/-- Prove `IsStableModel P I` by building and checking a derivation
    certificate. Both side conditions are closed by `decide`, so the result
    is kernel-checked. -/
macro "asp_check" : tactic =>
  `(tactic| exact stable_of_certificate (by decide) (by decide))

/-! ## Exhaustiveness.

A certificate says *this* interpretation is an answer set. The other half —
*these are all of them* — is available too, but only by evaluation: the
enumerator is complete, so anything it does not list is not an answer set.
That is enough to prove a program has exactly the answer sets it has, and it
is what a succinct refutation certificate would have to replace. -/

theorem not_stable_of_not_enumerated {P : Program α} {I : Interp α}
    (h : ¬ ∃ J ∈ P.stableModelsFast, Interp.equiv I J = true) : ¬ IsStableModel P I :=
  fun hS => h (stableModelsFast_complete P hS)

theorem cycleProgram_answerSets :
    cycleProgram.stableModelsFast = [["p", "q"]] := by decide

/-- Every answer set of `p ← q. q ← p. p ← not r.` is `{p, q}` — a complete
    description of the program's answer sets, kernel-checked. -/
example (I : Interp String) (hS : IsStableModel cycleProgram I) :
    Interp.equiv I ["p", "q"] = true := by
  obtain ⟨J, hJ, hIJ⟩ := stableModelsFast_complete cycleProgram hS
  rw [cycleProgram_answerSets] at hJ
  rcases List.mem_singleton.mp hJ with rfl
  exact hIJ

/-- `p ← not p.` -/
def oddLoop : Program String := [{ head := "p", neg := ["p"] }]

theorem oddLoop_no_answerSet : oddLoop.stableModelsFast = [] := by decide

/-- It has no answer set at all. -/
example (I : Interp String) : ¬ IsStableModel oddLoop I := by
  refine not_stable_of_not_enumerated ?_
  rw [oddLoop_no_answerSet]
  rintro ⟨J, hJ, _⟩
  cases hJ

/-! ## Examples.

The certificate is also the readable part: it says *why* the interpretation
is an answer set, rule by rule. -/

/-- A chain of three atoms used to demonstrate derivation certificates. -/
def certEx : Program String :=
  [ { head := "a" }
  , { head := "b", pos := ["a"] }
  , { head := "c", pos := ["b"], neg := ["d"] } ]

example : IsStableModel certEx ["a", "b", "c"] := by asp_check

example : IsStableModel chainProgram ["a", "b"] := by asp_check

-- Unfounded atoms have no certificate: `p ← p.` derives nothing.

end LeanASP
