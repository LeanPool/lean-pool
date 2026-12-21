/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProtectedTapeModel
public import LeanPool.ConservedThermalRegister.C200NamedFrame

/-! # Exact transport of the compact finite tape model to the v30 input implementation -/

@[expose] public section

namespace C200.Protected.Tape

open C200.Coding.InnerBits
local notation "DState" => Parameter.Dyadic.State
local notation "DProgram" => Parameter.Dyadic.Machine

/-- Relabel a move, keeping its direction and its one-cell scope. -/
def toMove : Direction → Parameter.Dyadic.Move
  | .left => .left
  | .right => .right
  | .stay => .stay

/-- Interpret the finite table entry with exactly its cell, output, and sign. -/
def toInstruction {n : ℕ} : Instruction n → Parameter.Dyadic.Action n
  | .halt => .stop
  | .write q c m e s => .step q c (toMove m) e s

/-- The native finite table has the same entry at every state and work symbol. -/
def nativeProgram (P : Program) : DProgram :=
  ⟨P.statesMinusOne, fun s c => toInstruction (P.next s c)⟩

/-- Read every native tape field including head, clock flag, and all emitted bits. -/
def snapshot (s : DState n) : Snapshot n :=
  ⟨s.st, s.left, s.hd, s.right, s.out, s.neg, s.done⟩

private theorem local_tick (P : Program) (s : DState P.statesMinusOne) :
    snapshot (Parameter.Dyadic.tick (nativeProgram P) s) = advance P (snapshot s) :=
  by
  cases fin : s.done
  · cases act : P.next s.st s.hd with
    | halt =>
      simp only [Parameter.Dyadic.tick, nativeProgram, toInstruction, fin, Bool.false_eq_true,
        ite_false, act, advance, snapshot]
    | write q c m e sign =>
      cases m <;>
          simp only [Parameter.Dyadic.tick, nativeProgram, toInstruction, fin,
            Bool.false_eq_true, ite_false, act, advance, snapshot, toMove] <;>
        rfl
  · simp [Parameter.Dyadic.tick, advance, snapshot, fin]; rfl

/-- Exact state readback for every precision and every finite fuel, not merely
    observational equivalence at the deadline or a value-only equality. -/
theorem full_trace (P : Program) (b t : ℕ) :
    snapshot (Parameter.Dyadic.run (nativeProgram P) b t) = execute P b t := by
  induction t with
  | zero => rfl
  | succ t
    ih =>
    rw [execute, Parameter.Dyadic.run, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (local_tick _ _).trans (congrArg (advance P) ih)

private theorem same_unsigned (bits : List Bool) : unsigned bits = value bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change b.toNat + 2 * unsigned bs = b.toNat + 2 * value bs
    rw [ih]

theorem same_signed (s : DState n) : signed (snapshot s) = Parameter.Dyadic.signed s := by
  simp [signed, snapshot, Parameter.Dyadic.signed, same_unsigned]

/-- Every compact protected input supplies the original, fully funded name with
    precisely the same polynomial deadline, precision, bit values, and stop flag. -/
def nativeName (P : Name x) : Parameter.Dyadic.PolyName x
    where
  prog := nativeProgram P.program
  coeff := P.coefficient
  power := P.exponent
  halted := fun b => by
    exact (congrArg Snapshot.stopped (full_trace P.program b (gas P b))).trans (P.halts b)
  correct := fun b =>
    by
    have h := (same_signed (Parameter.Dyadic.run (nativeProgram P.program) b (gas P b))).symm
    rw [full_trace] at h
    change
      |(Parameter.Dyadic.signed (Parameter.Dyadic.run _ b (gas P b)) : ℝ) - 2 ^ b * x| ≤ 1
    rw [h]
    exact P.accuracy b

/-- Deadline output, old polynomial steps, and the fixed read-back cost agree
    exactly on every query. No runtime estimate is used as an input premise. -/
theorem native_input_exact (P : Name x) (p : ℕ) :
    (nativeName P).fuel (p + 2) = gas P (p + 2) ∧
      (nativeName P).fn (p + 2) = signed (emission P (p + 2)) ∧
        (Parameter.Dyadic.frame (nativeName P) p).runFee = endpointInputFee P p :=
  by
  refine ⟨rfl, ?_, rfl⟩
  have h :=
    (same_signed
        (Parameter.Dyadic.run (nativeProgram P.program) (p + 2) (gas P (p + 2)))).symm
  rw [full_trace] at h
  exact h

/-- The two rational guards that actually feed the original thermal calculation
    agree exactly with the independent tape specification, not just to a tolerance. -/
theorem native_endpoints (P : Name x) (p : ℕ) (upper : Bool) :
    Parameter.Dyadic.bound (nativeName P).fn p upper = endpoint P p upper :=
  by
  unfold Parameter.Dyadic.bound Parameter.Dyadic.center Parameter.Dyadic.denom endpoint
  rw [(native_input_exact P p).2.1]

/-- Charged, actual output words of the original guard builder for each compact
    name, including both Boolean arithmetic calls and all three tapes per guard. -/
theorem native_preprocessor (P : Name x) (p : ℕ) :
    let fr := Parameter.Dyadic.frame (nativeName P) p
    fr.lo.matches (endpoint P p false) ∧
      fr.hi.matches (endpoint P p true) ∧
        fr.runFee = endpointInputFee P p ∧
          fr.fee ≤ (Parameter.Dyadic.framePoly (nativeName P)).eval p :=
  by
  obtain ⟨lo, hi, fee⟩ := Parameter.Dyadic.frame_spec (nativeName P) p
  rw [native_endpoints] at lo hi
  exact ⟨lo, hi, (native_input_exact P p).2.2, fee⟩

/-- Parse a native one-cell head move into the protected finite alphabet. -/
def fromMove : Parameter.Dyadic.Move → Direction
  | .left => .left
  | .right => .right
  | .stay => .stay

/-- Read back one native finite table instruction with all five fields intact. -/
def fromInstruction {n : ℕ} : Parameter.Dyadic.Action n → Instruction n
  | .stop => .halt
  | .step q c m e s => .write q c (fromMove m) e s

/-- Re-encode any original paid finite name program with no new premise. -/
def compactProgram (P : DProgram) : Program :=
  ⟨P.n, fun q c => fromInstruction (P.instr q c)⟩

private theorem roundtrip_instruction {n : ℕ} (a : Parameter.Dyadic.Action n) :
    toInstruction (fromInstruction a) = a := by
  cases a with
  | stop => rfl
  | step q c m e s => cases m <;> rfl

theorem roundtrip_program (P : DProgram) : nativeProgram (compactProgram P) = P := by
  cases P with
  | mk n
    f =>
    change
      Parameter.Dyadic.Machine.mk n (fun q c => toInstruction (fromInstruction (f q c))) = _
    congr 1
    funext q c
    exact roundtrip_instruction (f q c)

theorem compact_trace (P : DProgram) (b t : ℕ) :
    execute (compactProgram P) b t = snapshot (Parameter.Dyadic.run P b t) := by
  cases P with
  | mk n
    f =>
    have h := (full_trace (compactProgram (Parameter.Dyadic.Machine.mk n f)) b t).symm
    have eq : (fun q c => toInstruction (fromInstruction (f q c))) = f :=
      funext fun q => funext fun c => roundtrip_instruction (f q c)
    change
      _ =
        snapshot
          (Parameter.Dyadic.run
            (Parameter.Dyadic.Machine.mk n
              (fun q c => toInstruction (fromInstruction (f q c))))
            b t) at h
    rw [eq] at h
    exact h

/-- Original and protected input premises are equivalent, not a trade of shorter
    definitions for stronger hypotheses about the two physical real names. -/
def compactName (P : Parameter.Dyadic.PolyName x) : Name x
    where
  program := compactProgram P.prog
  coefficient := P.coeff
  exponent := P.power
  halts := fun b => by
    rw [compact_trace]
    exact P.halted b
  accuracy := fun b => by
    rw [compact_trace]
    have eq :=
      congrArg (fun z : ℤ => |(z : ℝ) - 2 ^ b * x|)
        (same_signed (Parameter.Dyadic.run P.prog b (P.coeff * (b + 1) ^ P.power)))
    exact eq.le.trans (P.correct b)

theorem name_contract_iff (x : ℝ) :
    Nonempty (Name x) ↔ Nonempty (Parameter.Dyadic.PolyName x) :=
  ⟨fun ⟨n⟩ => ⟨nativeName n⟩, fun ⟨n⟩ => ⟨compactName n⟩⟩

end C200.Protected.Tape
