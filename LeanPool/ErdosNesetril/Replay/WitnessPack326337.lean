/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.WitnessPack000325

/-! Keep the WitnessPack326337 replay names for the shared WitnessPack implementation. -/

@[expose] public section
namespace EN.Certificate.WitnessPack326337

@[inherit_doc EN.Certificate.WitnessPack000325.Entry]
abbrev Entry := @EN.Certificate.WitnessPack000325.Entry

namespace Entry

/-- Construct a witness entry from its check and the construction justified by it. -/
abbrev mk := @EN.Certificate.WitnessPack000325.Entry.mk

@[inherit_doc EN.Certificate.WitnessPack000325.Entry.test]
abbrev test {α : Type} (entry : Entry α) :=
  EN.Certificate.WitnessPack000325.Entry.test entry

@[inherit_doc EN.Certificate.WitnessPack000325.Entry.finish]
abbrev finish {α : Type} (entry : Entry α) :=
  EN.Certificate.WitnessPack000325.Entry.finish entry

end Entry

@[inherit_doc EN.Certificate.WitnessPack000325.defer]
abbrev defer := @EN.Certificate.WitnessPack000325.defer

@[inherit_doc EN.Certificate.WitnessPack000325.valid]
abbrev valid := @EN.Certificate.WitnessPack000325.valid

@[inherit_doc EN.Certificate.WitnessPack000325.collect]
abbrev collect := @EN.Certificate.WitnessPack000325.collect

@[inherit_doc EN.Certificate.WitnessPack000325.build]
abbrev build := @EN.Certificate.WitnessPack000325.build

theorem count {α : Type} (xs : List (Entry α)) (h : valid xs = true) :
    (collect xs h).length = xs.length :=
  EN.Certificate.WitnessPack000325.count xs h

end EN.Certificate.WitnessPack326337
