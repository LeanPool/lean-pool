/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformInputRead
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformIndexEncoding

/-!
# One-pass unary tuple parsing

Each field is parsed by a finite-control loop that counts its initial run
of ones in its assigned register and consumes its zero terminator. The
program short-circuits to false when a terminator is missing, and checks
the Right marker immediately after the final field (Holzer, Lemma 7 and
Theorem 8).
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- The tail layout drops the first register while retaining disjointness. -/
def UniformRegLayout.tail {k d r : ℕ}
    (L : UniformRegLayout k d (r + 1)) : UniformRegLayout k d r where
  reg := fun i => L.reg i.succ
  apart := by
    intro i j hij
    apply L.apart i.succ j.succ
    intro h
    apply hij
    exact Fin.succ_injective _ h

/-- The reserved head remains disjoint from every register in a tail layout. -/
def UniformInputLayout.tail {k d r : ℕ}
    (L : UniformInputLayout k d (r + 1)) : UniformInputLayout k d r where
  registers := L.registers.tail
  readHead := L.readHead
  readFresh := by
    intro h
    apply L.readFresh
    obtain ⟨j, hj⟩ := h
    exact ⟨j.succ, hj⟩

/-- Clear every register of a finite tuple layout. -/
def uniformClearFields {k d : ℕ} :
    ∀ {r : ℕ}, UniformRegLayout k d r → HeadProg k Unit
  | 0, _ => .ret ()
  | r+1, L =>
      headSeq (uniformClear (L.reg (0 : Fin (r+1))))
        (uniformClearFields L.tail)

/-- Clearing a finite tuple layout is deterministic. -/
theorem uniformClearFields_det {k d : ℕ} :
    ∀ {r : ℕ} (L : UniformRegLayout k d r),
      HeadDet (uniformClearFields L)
  | 0, _ => HeadDet.ret ()
  | r+1, L =>
      headSeq_det (uniformClear_det (L.reg (0 : Fin (r+1))))
        (uniformClearFields_det L.tail)

/-- Continue a unary field while the current input symbol is one. -/
def uniformUnaryRunBody {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) (_ : Unit) : HeadProg k (Unit ⊕ Unit) :=
  headBind (.read i) fun a =>
    if a = .bit true then
      headSeq (uniformShift true R)
        (headSeq (headInputMove i .right) (.ret (.inl ())))
    else
      .ret (.inr ())

/-- Scan a maximal run of ones, leaving the head at its first non-one
symbol (Holzer, Lemma 7). -/
def uniformUnaryRun {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) : HeadProg k Unit :=
  .loop inferInstance (uniformUnaryRunBody R i) ()

/-- The unary run scan is deterministic. -/
private theorem uniformUnaryRun_det {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) : HeadDet (uniformUnaryRun R i) := by
  unfold uniformUnaryRun
  apply HeadDet.loop
  intro _
  unfold uniformUnaryRunBody
  apply HeadDet.bind (HeadDet.read i)
  intro a
  by_cases h : a = .bit true
  · rw [ite_eq_left h]
    exact headSeq_det (uniformShift_det true R)
      (headSeq_det (headInputMove_holds k i .right).1
        (HeadDet.ret (Sum.inl ())))
  · rw [ite_eq_right h]
    exact HeadDet.ret (Sum.inr ())

/-- A field is successful precisely when its run of ones is followed by
a zero; the zero is consumed before the next field starts (Holzer, Lemma 7). -/
def uniformUnaryField {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) : HeadProg k Bool :=
  headSeq (uniformUnaryRun R i)
    (headBind (.read i) fun a =>
      if a = .bit false then
        headSeq (headInputMove i .right) (.ret true)
      else
        .ret false)

/-- A unary field parser is deterministic. -/
theorem uniformUnaryField_det {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) : HeadDet (uniformUnaryField R i) := by
  unfold uniformUnaryField
  exact headSeq_det (uniformUnaryRun_det R i)
    (HeadDet.bind (HeadDet.read i) (fun a => by
      by_cases h : a = .bit false
      · rw [ite_eq_left h]
        exact headSeq_det (headInputMove_holds k i .right).1 (HeadDet.ret true)
      · rw [ite_eq_right h]
        exact HeadDet.ret false))

/-- Parse the remaining fixed list of fields, stopping at the first
missing terminator. After the final field, the Right marker is mandatory. -/
def uniformParseFields {k d : ℕ} :
    ∀ {r : ℕ}, UniformInputLayout k d r → HeadProg k Bool
  | 0, L =>
      headBind (.read L.readHead) fun a => .ret (a = .rightEnd)
  | r+1, L =>
      headBind (uniformUnaryField
        (L.registers.reg (0 : Fin (r+1))) L.readHead) fun ok =>
        if ok then uniformParseFields L.tail else .ret false

/-- The fixed-arity field parser is deterministic. -/
theorem uniformParseFields_det {k d : ℕ} :
    ∀ {r : ℕ} (L : UniformInputLayout k d r),
      HeadDet (uniformParseFields L)
  | 0, L =>
      HeadDet.bind (HeadDet.read L.readHead) (fun a => HeadDet.ret _)
  | r+1, L =>
      HeadDet.bind
        (uniformUnaryField_det (L.registers.reg (0 : Fin (r+1))) L.readHead)
        (fun ok => by
          by_cases h : ok = true
          · rw [ite_eq_left h]
            exact uniformParseFields_det L.tail
          · rw [ite_eq_right h]
            exact HeadDet.ret false)

/-- Parse the actual input as exactly a tuple of the fixed arity. The
program makes one left-to-right sweep and rejects missing or extra fields. -/
def uniformParseTuple {k d r : ℕ}
    (L : UniformInputLayout k d r) : HeadProg k Bool :=
  headSeq (uniformClearFields L.registers)
    (headSeq (uniformInputRewind L.readHead)
      (headSeq (headInputMove L.readHead .right)
        (uniformParseFields L)))

/-- The one-pass tuple parser is deterministic. -/
theorem uniformParseTuple_det {k d r : ℕ}
    (L : UniformInputLayout k d r) :
    HeadDet (uniformParseTuple L) :=
  headSeq_det (uniformClearFields_det L.registers)
    (headSeq_det (uniformInputRewind_det L.readHead)
      (headSeq_det (headInputMove_holds k L.readHead .right).1
        (uniformParseFields_det L)))

/-- The graph-query parser is the same one-pass parser with one extra
candidate field, matching the argument order of the graph code. -/
def uniformParseQuery {k d r : ℕ}
    (L : UniformInputLayout k d (r + 1)) : HeadProg k Bool :=
  uniformParseTuple L

/-- The graph-query parser is deterministic. -/
theorem uniformParseQuery_det {k d r : ℕ}
    (L : UniformInputLayout k d (r + 1)) :
    HeadDet (uniformParseQuery L) :=
  uniformParseTuple_det L


end Agafonov.Holzer
