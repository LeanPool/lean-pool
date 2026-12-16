/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

/-!
# Answer Set Programming — core semantics

A normal logic program rule has the form

    head ← p₁, …, pₘ, not n₁, …, not nₖ

with `head, pᵢ, nⱼ` atoms drawn from a type `α` with decidable equality.

Semantics:

* `Rule.fires r I`     — `Prop`-valued firing predicate (decidable).
* `Models P I`         — `I` satisfies every fired rule (declarative).
* `reduct P I`         — Gelfond–Lifschitz reduct `Pᴵ`.
* `step`, `stepIter`   — accumulating immediate-consequence operator.
* `leastModel P`       — `stepIter` for `|atoms(P)| + 1` rounds.
* `IsStableModel P I`  — `I` set-equals `leastModel (reduct P I)`.

Everything is `Decidable` and executable; `stableModels` enumerates every
stable model of a program over the atoms it mentions. Theorems live in
`LeanASP/Theorems.lean`.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-- A normal-program rule `head ← pos, not neg`. -/
structure Rule (α : Type) where
  /-- The atom derived when the body fires. -/
  head : α
  /-- Atoms required to be present. -/
  pos  : List α := []
  /-- Atoms required to be absent. -/
  neg  : List α := []
deriving DecidableEq, Repr

/-- A finite list of normal logic-program rules. -/
abbrev Program α := List (Rule α)
/-- A finite interpretation represented by its list of true atoms. -/
abbrev Interp  α := List α

/-- Set-equality on interpretations (mutual subset). -/
def Interp.equiv (I J : Interp α) : Bool :=
  I.all (· ∈ J) && J.all (· ∈ I)

/-- A rule fires under `I` iff every positive-body atom is in `I` and every
    negative-body atom is absent from `I`. Stated as `Prop` to make later
    proofs cleaner; decidability is automatic. -/
def Rule.fires (r : Rule α) (I : Interp α) : Prop :=
  (∀ p ∈ r.pos, p ∈ I) ∧ (∀ n ∈ r.neg, n ∉ I)

instance (r : Rule α) (I : Interp α) : Decidable (r.fires I) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `I` models `P` iff every fired rule's head is in `I`. -/
def Models (P : Program α) (I : Interp α) : Prop :=
  ∀ r ∈ P, r.fires I → r.head ∈ I

instance (P : Program α) (I : Interp α) : Decidable (Models P I) := by
  unfold Models; exact inferInstance

/-- A rule is *positive* when its negative body is empty. -/
def Rule.isPositive (r : Rule α) : Prop := r.neg = []

/-- A program is positive iff all of its rules are. -/
def Program.isPositive (P : Program α) : Prop :=
  ∀ r ∈ P, r.isPositive

/-- One step of the immediate-consequence operator, accumulating into `I`.
    Heads already in `I` are dropped, so the interpretation stops growing at
    the fixpoint; `Interp.equiv` compares as sets, so this is invisible to the
    semantics and only bounds the list length. -/
def step (P : Program α) (I : Interp α) : Interp α :=
  I ++ ((P.filter (fun r => decide (r.fires I))).map (·.head)).filter (fun a => decide (a ∉ I))

/-- Iterate `step` from the empty interpretation. -/
def stepIter (P : Program α) : Nat → Interp α
  | 0     => []
  | n + 1 => step P (stepIter P n)

/-- Atoms mentioned anywhere in `P` — the universe for `stableModels`.
    Allowed to contain duplicates; downstream uses only set-membership. -/
def Program.atoms (P : Program α) : List α :=
  P.flatMap fun r => r.head :: r.pos ++ r.neg

/-- Least model of a positive program: enough iterations of `step` to reach a
    fixpoint, which Theorems.lean shows is `|atoms(P)| + 1`. -/
def leastModel (P : Program α) : Interp α :=
  stepIter P (P.atoms.length + 1)

/-- Iterate `step` from `I`, stopping as soon as a round adds nothing. `step`
    only ever appends atoms that are new, so "adds nothing" is a length check.
    `n` is fuel; `Theorems.lean` shows `|atoms(P)| + 1` is always enough. -/
def stepUntil (P : Program α) : Nat → Interp α → Interp α
  | 0, I => I
  | n + 1, I => if (step P I).length = I.length then I else stepUntil P n (step P I)

/-- Least model with early exit. Set-equal to `leastModel`
    (`leastModelFast_equiv`), and the difference between iterating once per
    atom and iterating once per derivation level. -/
def leastModelFast (P : Program α) : Interp α :=
  stepUntil P (P.atoms.length + 1) []

/-- Gelfond–Lifschitz reduct: drop rules whose ¬-body meets `I`, erase ¬-body. -/
def reduct (P : Program α) (I : Interp α) : Program α :=
  (P.filter (fun r => decide (∀ n ∈ r.neg, n ∉ I))).map (fun r => { r with neg := [] })

/-- `I` is a stable model of `P` iff it equals the least model of the reduct. -/
def IsStableModel (P : Program α) (I : Interp α) : Prop :=
  Interp.equiv I (leastModel (reduct P I)) = true

instance (P : Program α) (I : Interp α) : Decidable (IsStableModel P I) := by
  unfold IsStableModel; exact inferInstance

/-- All subsets of a list — the candidate interpretations. -/
def List.allSubsets : List α → List (List α)
  | []      => [[]]
  | x :: xs =>
      let rest := allSubsets xs
      rest ++ rest.map (x :: ·)

/-- Enumerate every stable model of `P` over the atoms it mentions.
    We dedupe the atom list so the candidate space is `2^{|distinct atoms|}`. -/
def Program.stableModels (P : Program α) : List (Interp α) :=
  (List.allSubsets P.atoms.eraseDups).filter (IsStableModel P ·)

/-- The atoms that occur as a head. A stable model can contain nothing else
    (`stable_supported_strong`). -/
def Program.headAtoms (P : Program α) : List α := (P.map Rule.head).eraseDups

/-- Heads of rules with an empty body: true in every stable model. -/
def Program.factAtoms (P : Program α) : List α :=
  ((P.filter (fun r => r.pos.isEmpty && r.neg.isEmpty)).map Rule.head).eraseDups

/-- Heads outside a supplied set of already fixed atoms. -/
def Program.headsOutside (P : Program α) (fixed : Interp α) : Interp α :=
  P.headAtoms.filter (fun a => decide (a ∉ fixed))

/-- Heads that are not already forced by a fact — the only real choices. -/
def Program.openAtoms (P : Program α) : List α := P.headsOutside P.factAtoms

/-- Stability, decided through `leastModelFast`. -/
def IsStableModelFast (P : Program α) (I : Interp α) : Prop :=
  Interp.equiv I (leastModelFast (reduct P I)) = true

instance (P : Program α) (I : Interp α) : Decidable (IsStableModelFast P I) := by
  unfold IsStableModelFast; exact inferInstance

/-- Enumerate the stable models, fixing the facts and choosing among the
    remaining heads, with the early-exit least model. On a grounded program
    most atoms are facts or body-only, so this is `2^{|open heads|}` instead
    of `2^{|atoms|}`. Proved equivalent to `stableModels` in `Theorems.lean`. -/
def Program.stableModelsFast (P : Program α) : List (Interp α) :=
  let fixed := P.factAtoms
  ((List.allSubsets (P.headsOutside fixed)).map (fixed ++ ·)).filter (IsStableModelFast P ·)

end LeanASP
