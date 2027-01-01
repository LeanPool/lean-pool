/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Level

/-!
# Invariant: representation by a public sum of block products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {c : Scale}

open scoped Classical in
/-- An input for every tick. -/
@[oom_inline] abbrev Tape (c : Scale) := c.Tick → c.Input

open scoped Classical in
/-- An instruction for single block -/
@[ext] structure Command (l : Level c) (key : Bank) where
  /-- The element of `key.α` carried by the single-block command. -/
  knob : key.α
  /-- The map reading, for each time of the level, a tick of `c`. -/
  read : l.Time → c.Tick

open scoped Classical in
/-- A ticket for a weighted block product -/
@[ext] structure Ticket (l : Level c) (key : Bank) where
  /-- The Boolean flag of the ticket. -/
  ok : Bool
  /-- The signed exponent weighting the ticket, bounded by `l.cap`. -/
  exp : Signed l.cap
  /-- The single-block command assigned to each block of the level. -/
  cmd : l.Block → Command l key

section
variable (l : Level c) (key : Bank)
derive_bus Command l key
derive_bus Ticket l key
end

open scoped Classical in
/-- Block input type -/
@[oom_inline] abbrev Frame (l : Level c) (key : Bank) :=
  key.α × (l.Time → c.Input)

open scoped Classical in
/-- The frame read by a command: its knob together with the tape inputs at the times it reads. -/
def Command.frame {l : Level c} {key : Bank}
    (p : Command l key) (x : Tape c) : Frame l key :=
  (p.knob, fun i => x (p.read i))

open scoped Classical in
/-- Two-level representation with size budgets from `Level`:
* public part generates tickets from indices
* block hardware gets knob and tick data, computes by guess sum
  and Tag calls -/
structure Rep (l : Level c) where
  /-- The bank indexing the terms of the public sum. -/
  index : Bank
  /-- The bank of keys used in commands, of width at most `l.knob`. -/
  key : Bank
  /-- The bank of private guesses, of width at most `l.mass`. -/
  bank : Bank
  small : width index.α ≤ l.bits
  size_key : width key.α ≤ l.knob
  size_bank : width bank.α ≤ l.mass
  /-- The map issuing a ticket for each value of the index. -/
  issue : index.α → Ticket l key
  gates_issue : Gates issue l.admin
  /-- Block circuit function per guess, producing sign and queries -/
  run : Frame l key × bank.α → Finish l.n l.w (Fin l.calls)
  gates : Gates run l.cost

open scoped Classical in
attribute [wire_rule] Rep.gates_issue Rep.gates
open scoped Classical in
attribute [oom_hint] Rep.small Rep.size_key Rep.size_bank

variable {l : Level c} (r : Rep l)

open scoped Classical in
/-- Value at one block -/
def Rep.block (y : Frame l r.key) : ℚ :=
  ∑ u, weight (r.run (y, u))

open scoped Classical in
/-- Ticket summand (dyadic weight × product of block values; or zero) -/
def Rep.term (p : Ticket l r.key) (x : Tape c) : ℚ :=
  if p.ok then 2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x)
  else 0

open scoped Classical in
/-- Represented function, summing over public indices -/
def Rep.eval (x : Tape c) : ℚ :=
  ∑ i, r.term (r.issue i) x

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
