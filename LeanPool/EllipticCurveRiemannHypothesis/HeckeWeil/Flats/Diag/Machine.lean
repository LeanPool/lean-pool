/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.SpeedSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Diag.Program

/-!
# A shell controller that can run any Plan

Its guesses form a database positioned in rows, one column per lane.
The program gives one two-input equation per bit.
Loops or guesses are fine; sum over all satisfying databases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale

open scoped Classical in
/-- Read from a bit representation (total with fallback). -/
@[wire_rule] def receive {α : Type} [Bus α] (fallback : α) (b : Pin α → Bool) : α :=
  (decode? α b).getD fallback

open scoped Classical in
lemma receive_eq {α : Type} [Bus α] {fallback : α} {b : Pin α → Bool} {a : α}
    (h : ∀ i, b i = send a i) : receive fallback b = a := by
  simp [receive, (decode_eq b a).mpr (funext h)]

variable (c : Scale)

open scoped Classical in
/-- Database row count. -/
@[oom_hint] def rows := c.E / c.H / c.J ^ 4

open scoped Classical in
/-- Row index. -/
@[oom_inline] abbrev Row := Fin (rows c)

open scoped Classical in
/-- Column (lane). -/
@[oom_inline] abbrev Col := Fin c.H

open scoped Classical in
/-- Bit position. -/
@[oom_inline] abbrev Position := Row c × Col c

open scoped Classical in
/-- Database bits. -/
@[oom_inline] abbrev Base := Position c → Bool

open scoped Classical in
/-- Database equation. -/
@[oom_inline] abbrev Instruction := Eqn (Position c)

open scoped Classical in
/-- One equation per bit. -/
@[oom_inline] abbrev Software := Position c → Instruction c

open scoped Classical in
/-- Enable flag and exponent. -/
@[oom_inline] abbrev Control := Bool × Signed c.shellExp

open scoped Classical in
/-- Setting and addresses for one tick. -/
@[oom_inline] abbrev Fields := c.Setting × (c.Slot → c.Addr)

open scoped Classical in
/-- Whole command plus flag, in logical groups for filling the database. -/
@[oom_inline] abbrev Display := Control c × (c.Tick → Fields c)

open scoped Classical in
/-- Tick batch index. -/
@[oom_inline] abbrev Batch := Fin (c.T / c.H)

open scoped Classical in
/-- Group ticks into batches, one tick per lane per batch. -/
def stripe : c.Tick ≃ Batch c × Col c :=
  Fintype.equivOfCardEq (by oom)

open scoped Classical in
/-- Lane for storing control. -/
def firstCol : Col c := ⟨0, by oom⟩

open scoped Classical in
/-- Fallback command. -/
def idle : c.Cmd := ⟨default, fun _ _ => ⟨0, by oom⟩, default⟩

open scoped Classical in
/-- Fallback fields. -/
def idleData : Fields c := (default, fun _ => ⟨0, by oom⟩)

open scoped Classical in
/-- Output positions use static rows within each tick stripe.
Batch sized to match the accelerator. -/
def layout : (Pin (Control c) ⊕ (Batch c × Pin (Fields c))) ↪ Row c :=
  embed (by oom)

open scoped Classical in
/-- Row for a control bit. -/
def controlRow (p : Pin (Control c)) := layout c (.inl p)

open scoped Classical in
/-- Row for one field bit in that batch. -/
def fieldRow (i : Batch c) (p : Pin (Fields c)) := layout c (.inr (i, p))

open scoped Classical in
/-- Position of each display bit. -/
def location : Pin (Display c) ↪ Position c where
  toFun
    | .inl p => (controlRow c p, firstCol c)
    | .inr ⟨t, p⟩ => (fieldRow c (stripe c t).1 p, (stripe c t).2)
  inj' := by
    rintro (p | ⟨t, p⟩) (q | ⟨v, q⟩) e
    all_goals have h := (layout c).injective (congrArg Prod.fst e)
    · cases h; rfl
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      have c1 := congrArg Prod.fst h'
      have c2 := congrArg Prod.snd e
      have tv : t = v := (stripe c).injective (Prod.ext c1 c2)
      subst v; cases h'; rfl

variable {c}

open scoped Classical in
/-- Control decoded. -/
def control (d : Base c) : Control c :=
  receive default (fun p => d (controlRow c p, firstCol c))

open scoped Classical in
/-- Fields decoded. -/
def fields (d : Base c) (t : c.Tick) : Fields c :=
  receive (idleData c) (fun p => d (fieldRow c (stripe c t).1 p, (stripe c t).2))

open scoped Classical in
/-- Whole display decoded. -/
def display (d : Base c) : Display c := (control d, fields d)

open scoped Classical in
lemma display_location (d : Base c) (a : Display c)
    (h : ∀ p, d (location c p) = send a p) :
    display d = a :=
  Prod.ext (receive_eq fun p => h (.inl p))
    (funext fun t => receive_eq fun p => h (.inr ⟨t, p⟩))

open scoped Classical in
/-- Extract command. -/
def readout (v : Display c) : c.Cmd :=
  ⟨fun t => (v.2 t).1, fun t => (v.2 t).2, v.1.2⟩

open scoped Classical in
/-- Encode an optional command. -/
def sendCmd (x : Option c.Cmd) : Display c :=
  let d := x.getD (idle c)
  ((x.isSome, d.exponent), fun t => (d.setting t, d.addr t))

open scoped Classical in
/-- Command decoded. -/
def command (d : Base c) := readout (display d)

open scoped Classical in
/-- Program equations checked, enable on. -/
def runs (p : Software c) (d : Base c) : Prop :=
  Sat p d ∧ (control d).1

open scoped Classical in
/-- Add the command weights from all successful databases. -/
def machine (p : Software c) (w : c.Cmd → ℚ) : ℚ :=
  ∑ d, if runs p d then w (command d) else 0

open scoped Classical in
/-- Load the universal machine to emulate any Plan. The test-function
form lets us substitute the entire contraction and exponent weight. -/
theorem load_plan (u : c.Plan) :
    ∃ p : Software c, ∀ w, machine p w = ∑ b, (u.cmd b).elim 0 w := by
  have cost : Gates (fun b => sendCmd (u.cmd b)) (c.E / c.J ^ 5) := by
    change Gates (fun b => let x := u.cmd b; sendCmd x) _
    wire [sendCmd, u.gates]
    oom
  obtain ⟨p, h⟩ := program cost (by oom) (location c) display display_location
  refine ⟨p, fun w => ?_⟩
  specialize h (fun v => if v.1.1 then w (readout v) else 0)
  unfold machine
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro d _
    by_cases ok : Sat p d <;> simp [ok, runs, display, command] ;
      split <;> simp_all
  · apply Finset.sum_congr rfl
    intro b _
    cases u.cmd b <;> rfl

end OAI.NumberTheory.HeckeWeil.Flats.Diag
