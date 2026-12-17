/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DyadicNameWires

/-! # Finite-control fixed-parameter input machines for C200
The fixed input is unary precision on a binary work tape. One transition reads/writes one
cell and moves one place, updates the sign, and may emit at most one output bit. Thus a
large complete Gaussian row or a whole arbitrary-precision integer is never a unit step.
The manuscript assumes polynomial-time nameability of fixed u and T, not of any code output. -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
/-- A fixed machine's head move on its two-way unbounded binary work tape. -/
inductive Move
  | left
  | right
  | stay
/--
Elementary instruction, with a finite next state, a work cell, optional output bit and sign.
-/
inductive Action (n : ℕ)
  | stop
  | step (st : Fin (n + 1)) (cell : Option Bool) (mv : Move) (out : Option Bool) (neg : Bool)
/-- Finite-state signed fixed-point emitter; the transition table has only 3(n+1) entries. -/
structure Machine where
  /-- The finite-control bound, with states numbered from zero through `n`. -/
  n : ℕ
  /-- The instruction chosen by the control state and scanned symbol. -/
  instr : Fin (n + 1) → Option Bool → Action n
/-- Binary work-tape zipper, streamed result tape, sign, finite control and stop flag. -/
structure State (n : ℕ) where
  /-- The current finite control state. -/
  st : Fin (n + 1)
  /-- The portion of the work tape to the left of the head. -/
  left : List (Option Bool)
  /-- The scanned work-tape symbol, with `none` representing a blank. -/
  hd : Option Bool
  /-- The portion of the work tape to the right of the head. -/
  right : List (Option Bool)
  /-- The emitted bit tape accumulated by the program. -/
  out : List Bool
  /-- The sign bit of the emitted integer. -/
  neg : Bool
  /-- The flag that freezes the machine after it halts. -/
  done : Bool
/-- Initial work tape is a marker followed by b tally cells, with blanks elsewhere. -/
def start (n b : ℕ) : State n :=
  ⟨0, [], some false, List.replicate b (some true), [], false, false⟩
/-- Read the first tape cell, using a blank for an empty list. -/
def first (l : List (Option Bool)) : Option Bool :=
  l.head?.join
/-- A physical local tape step; halting freezes the output. -/
def tick (P : Machine) (c : State P.n) : State P.n :=
  if c.done then c
  else
    match P.instr c.st c.hd with
    | .stop => { c with done := true }
    | .step st cell mv b neg =>
      let v :=
        { c with st := st, hd := cell, out := b.elim c.out (fun x => x :: c.out), neg := neg }
      match mv with
      | .stay => v
      | .left => { v with left := v.left.tail, hd := first v.left, right := cell :: v.right }
      | .right =>
        { v with left := cell :: v.left, hd := first v.right, right := v.right.tail }
private theorem out_step (P : Machine) (c : State P.n) :
    (tick P c).out.length ≤ c.out.length + 1 :=
  by
  cases d : c.done
  · cases hi : P.instr c.st c.hd with
    | stop => simp [tick, d, hi]
    | step st cell mv b neg => cases mv <;> cases b <;> simp [tick, d, hi]
  · simp [tick, d]
/-- A bounded run of the finite table; polynomial fuel is part of the fixed name's contract.
-/
def run (P : Machine) (b t : ℕ) : State P.n :=
  (tick P)^[t] (start P.n b)
/-- One symbol per step bounds the entire returned magnitude (including high zero padding). -/
theorem run_output_length (P : Machine) (b t : ℕ) : (run P b t).out.length ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, Function.iterate_succ_apply']
    exact (out_step P (run P b t)).trans (Nat.add_le_add_right ih 1)
/-- Interpreted signed dyadic name, used only to specify the binary output's numerical value.
-/
def signed (c : State n) : ℤ :=
  if c.neg then -(value c.out : ℤ) else value c.out
/-- A fixed computable real, supplied by a genuine finite-state binary tape program that
halts within its given polynomial and returns a conventional one-ulp dyadic approximation. -/
structure PolyName (x : ℝ) where
  /-- The single binary program for every precision request. -/
  prog : Machine
  /-- The coefficient of the polynomial running-time bound. -/
  coeff : ℕ
  /-- The exponent of the polynomial running-time bound. -/
  power : ℕ
  halted : ∀ p, (run prog p (coeff * (p + 1) ^ power)).done = true
  correct : Names (fun p => signed (run prog p (coeff * (p + 1) ^ power))) x
/-- Fixed name's public bit-time budget for input precision b. -/
def PolyName.fuel (P : PolyName x) (b : ℕ) : ℕ :=
  P.coeff * (b + 1) ^ P.power
/-- Raw signed dyadic data returned by the actual bounded program. -/
def PolyName.fn (P : PolyName x) (b : ℕ) : ℤ :=
  signed (run P.prog b (P.fuel b))
/-- Native split input for the endpoint circuit is only a sign switch and fixed-width
wire pad/truncation on the actual emitted tape, not another integer encoding routine. -/
theorem signed_input (c : State n) (h : ℕ) (pos : Bool) :
    word h (magnitude (signed c) pos) = pad h (if pos != c.neg then c.out else []) :=
  by
  have z : word h 0 = pad h [] := rewire_any h []
  cases neg : c.neg <;> cases pos <;> simp [magnitude, signed, neg, rewire_any, z]
end C200.Coding.InnerBits.Parameter.Dyadic
