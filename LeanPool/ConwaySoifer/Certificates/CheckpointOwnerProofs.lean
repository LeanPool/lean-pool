/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConwaySoifer.Certificates.KernelReplay
public meta import Lean.Elab.Tactic.Basic  -- shake: keep
meta import Mathlib.Tactic.FinCases  -- shake: keep

/-! Owner enumeration and pointwise extensionality for checkpoint replay. -/

public section

namespace ConwaySoifer.Certificates

/-- Check a predicate on each of the ten possible owners. -/
theorem forall_checkpoint_owners {predicate : Fin 10 → Prop}
    (owner0 : predicate 0) (owner1 : predicate 1) (owner2 : predicate 2)
    (owner3 : predicate 3) (owner4 : predicate 4) (owner5 : predicate 5)
    (owner6 : predicate 6) (owner7 : predicate 7) (owner8 : predicate 8)
    (owner9 : predicate 9) : ∀ owner, predicate owner := by
  intro owner
  fin_cases owner
  · exact owner0
  · exact owner1
  · exact owner2
  · exact owner3
  · exact owner4
  · exact owner5
  · exact owner6
  · exact owner7
  · exact owner8
  · exact owner9

/-- Reconstruct a model equality from the fields checked for each owner. -/
theorem Model.ext_checkpoint_owners (M N : Model)
    (fields : ∀ owner, M.B owner = N.B owner ∧
      M.caps owner = N.caps owner ∧ M.ord owner = N.ord owner) : M = N :=
  Model.ext_fields M N (fun owner => (fields owner).1)
    (fun owner => (fields owner).2.1) (fun owner => (fields owner).2.2)

/-- Reconstruct a checkpoint model from point, cap, and flag checks on its owners.

Using `List.finRange` retains the enumeration used by `fin_cases`, so each field
check has the same owner order and the same auxiliary equality statements. -/
theorem Model.ext_checkpoint_field_checks (M N : Model)
    (points : List.Forall (fun owner => M.B owner = N.B owner) (List.finRange 10))
    (caps : List.Forall (fun owner => M.caps owner = N.caps owner) (List.finRange 10))
    (flags : List.Forall (fun owner => M.ord owner = N.ord owner) (List.finRange 10)) :
    M = N := by
  have check {predicate : Fin 10 → Prop}
      (checks : List.Forall predicate (List.finRange 10)) (owner : Fin 10) :
      predicate owner :=
    List.forall_iff_forall_mem.mp checks owner (List.mem_finRange owner)
  exact Model.ext_fields M N (check points) (check caps) (check flags)

public meta section

open Lean Elab Tactic

/-- Prove a closed checkpoint equality, checking points, caps, and flags in that
order across the ten owners. The order preserves the generated auxiliary lemmas. -/
elab (name := tacticCheckCheckpointFields) "check_checkpoint_fields" : tactic =>
  withoutRecover <| focusAndDone do
    evalTactic (← `(tactic| (
      apply Model.ext_checkpoint_owners
      intro owner
      fin_cases owner
      all_goals refine ⟨?_, ?_, ?_⟩)))
    let goals := (← getGoals).toArray
    let fields := #[
      ((← `(term| List IPoint)), "point lists"),
      ((← `(term| List Cap)), "cap lists"),
      ((← `(term| Option (Fin 6))), "flags")]
    let ownerCount := 10
    unless goals.size == ownerCount * fields.size do
      throwError "checkpoint replay expected a point, cap, and flag equality for each of ten owners"
    -- Split goals are grouped by owner, while auxiliary numbering follows field order.
    for ((fieldType, label), field) in fields.zipIdx do
      setGoals ((List.range ownerCount).map fun owner => goals[fields.size * owner + field]!)
      let mismatch := Syntax.mkStrLit s!"checkpoint replay expected an equality of {label}"
      evalTactic (← `(tactic| all_goals
        first
        | guard_target = (_ : $fieldType) = _
        | fail $mismatch
        as_aux_lemma => rfl))

end

end ConwaySoifer.Certificates
