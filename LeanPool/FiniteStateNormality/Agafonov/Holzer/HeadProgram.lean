/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Machine
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LogSpaceDefinitions
public import Mathlib.Logic.Relation

/-!
# Structured head programs and their compilation contract

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.  Finite-result
structured programs over `k` heads, their big-step semantics `HeadExec`,
syntactic determinism `HeadDet`, and the single contract `HeadCompileStatement`
that turns a program into a numbered Holzer instruction table.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Positions of the input heads, including the two endmarkers. -/
abbrev HeadPos (k n : ℕ) := Fin k → Fin (n+2)

/-- Convert a marked tape letter to the corresponding input symbol. -/
def headMarkInput : HolzerTapeSym Bool → Logspace.InputSymbol
  | .left => .leftEnd
  | .letter b => .bit b
  | .right => .rightEnd

/-- Initial placement of all the input heads. -/
def headOrigin (k n : ℕ) : HeadPos k n :=
  (HolzerInitial (k := k) (n := n) (0 : Fin 1)).pos

/-- Relation between head positions before and after a permitted move. -/
def HeadMotionRel {k : ℕ} (w : List Bool)
    (m : Fin k → HolzerDir) (p p' : HeadPos k w.length) : Prop :=
  HolzerLegal (fun i => HolzerRead w (p i)) m ∧
    ∀ i, Int.ofNat (p' i).val =
      Int.ofNat (p i).val + HolzerOffset (m i)

/-- Finite-result structured programs for the reverse of Holzer
Theorem 6. The explicit Fintype witnesses bound the branching of
syntax at bind and loop; the loop repeats one finite body family. -/
inductive HeadProg (k : ℕ) : Type → Type 1 where
  | ret {ρ : Type} (r : ρ) : HeadProg k ρ
  | fail {ρ : Type} : HeadProg k ρ
  | act (m : Fin k → HolzerDir) : HeadProg k Unit
  | read (i : Fin k) : HeadProg k Logspace.InputSymbol
  | pick {ρ : Type} (S : Finset ρ) : HeadProg k ρ
  | bind {σ ρ : Type} (F : Fintype σ)
      (p : HeadProg k σ) (f : σ → HeadProg k ρ) : HeadProg k ρ
  | loop {σ ρ : Type} (F : Fintype σ)
      (body : σ → HeadProg k (σ ⊕ ρ)) (s : σ) : HeadProg k ρ

/-- Run a head program and choose the continuation from its returned value. -/
def headBind {k : ℕ} {σ ρ : Type} [Fintype σ]
    (p : HeadProg k σ) (f : σ → HeadProg k ρ) : HeadProg k ρ :=
  .bind inferInstance p f

/-- Run two head programs in order, discarding the first result. -/
def headSeq {k : ℕ} {ρ : Type}
    (p : HeadProg k Unit) (q : HeadProg k ρ) : HeadProg k ρ :=
  headBind p (fun _ => q)

/-- Move one input head while all other heads stay still. -/
def headMoveAt {k : ℕ} (i : Fin k) (m : HolzerDir) :
    Fin k → HolzerDir :=
  fun j => if j = i then m else .stay

/-- Repeat a head program while a predicate on the observed symbol is true. -/
def headWhile {k : ℕ} (i : Fin k)
    (cond : Logspace.InputSymbol → Bool) (body : HeadProg k Unit) :
    HeadProg k Unit :=
  .loop (inferInstance : Fintype Unit)
    (fun _ => headBind (.read i) (fun a =>
      if cond a then headSeq body (.ret (.inl ()))
      else .ret (.inr ()))) ()

/-- Finite successful evaluations. No rule for fail; no rule for an
illegal motion. The loop repeats only on a returned continuation
state, not on an arbitrary unfinished execution. -/
inductive HeadExec {k : ℕ} (w : List Bool) :
    {ρ : Type} → HeadProg k ρ → HeadPos k w.length →
      ρ → HeadPos k w.length → Prop where
  | ret {ρ : Type} (r : ρ) (p : HeadPos k w.length) :
      HeadExec w (.ret r) p r p
  | act {m : Fin k → HolzerDir} {p p' : HeadPos k w.length} :
      HeadMotionRel w m p p' → HeadExec w (.act m) p () p'
  | read (i : Fin k) (p : HeadPos k w.length) :
      HeadExec w (.read i) p (headMarkInput (HolzerRead w (p i))) p
  | pick {ρ : Type} {S : Finset ρ} {r : ρ}
      (p : HeadPos k w.length) :
      r ∈ S → HeadExec w (.pick S) p r p
  | bind {σ ρ : Type} {F : Fintype σ}
      {p : HeadProg k σ} {f : σ → HeadProg k ρ}
      {u v z : HeadPos k w.length} {s : σ} {r : ρ} :
      HeadExec w p u s v → HeadExec w (f s) v r z →
      HeadExec w (.bind F p f) u r z
  | loopDone {σ ρ : Type} {F : Fintype σ}
      {body : σ → HeadProg k (σ ⊕ ρ)} {s : σ} {r : ρ}
      {u v : HeadPos k w.length} :
      HeadExec w (body s) u (.inr r) v →
      HeadExec w (.loop F body s) u r v
  | loopAgain {σ ρ : Type} {F : Fintype σ}
      {body : σ → HeadProg k (σ ⊕ ρ)} {s t : σ} {r : ρ}
      {u v z : HeadPos k w.length} :
      HeadExec w (body s) u (.inl t) v →
      HeadExec w (.loop F body t) v r z →
      HeadExec w (.loop F body s) u r z

/-- Syntactic global determinism, including all finite continuation
branches, not merely unique returned endpoints. -/
inductive HeadDet {k : ℕ} : {ρ : Type} → HeadProg k ρ → Prop where
  | ret {ρ : Type} (r : ρ) : HeadDet (.ret r : HeadProg k ρ)
  | fail {ρ : Type} : HeadDet (.fail : HeadProg k ρ)
  | act (m : Fin k → HolzerDir) : HeadDet (.act m)
  | read (i : Fin k) : HeadDet (.read i)
  | pick {ρ : Type} (S : Finset ρ) :
      (∀ a ∈ S, ∀ b ∈ S, a = b) → HeadDet (.pick S : HeadProg k ρ)
  | bind {σ ρ : Type} {F : Fintype σ}
      {p : HeadProg k σ} {f : σ → HeadProg k ρ} :
      HeadDet p → (∀ s, HeadDet (f s)) → HeadDet (.bind F p f)
  | loop {σ ρ : Type} {F : Fintype σ}
      {body : σ → HeadProg k (σ ⊕ ρ)} (s : σ) :
      (∀ t, HeadDet (body t)) → HeadDet (.loop F body s)

/-- A numbered table with a separate blocked return label for
each finite return value. -/
structure HeadCompiled (k : ℕ) (ρ : Type) where
  /-- Number of states in the compiled head program. -/
  states : ℕ
  /-- Control state that starts the program. -/
  entry : Fin states
  /-- Distinguished state for each possible return value. -/
  exit : ρ ↪ Fin states
  /-- Local machine instruction implementing the compiled program. -/
  instr : HolzerInstruction Bool k states

/-- One permitted local machine transition between configurations. -/
def HeadLocal {k q : ℕ} (δ : HolzerInstruction Bool k q)
    (w : List Bool) (p r : HolzerConfig k q w.length) : Prop :=
  ∃ a, HolzerLocalStep δ w p a r

/-- Correctness of the compiled head program with respect to its execution relation. -/
def HeadCompiledCorrect {k : ℕ} {ρ : Type}
    (p : HeadProg k ρ) (C : HeadCompiled k ρ) : Prop :=
  (∀ r, C.entry ≠ C.exit r) ∧
  (∀ r v, C.instr (C.exit r) v = ∅) ∧
  (HeadDet p → HolzerDeterministic C.instr) ∧
  ∀ (w : List Bool) (u v : HeadPos k w.length) (r : ρ),
    Relation.ReflTransGen (HeadLocal C.instr w)
      (⟨C.entry,u⟩ : HolzerConfig k C.states w.length)
      ⟨C.exit r,v⟩ ↔ HeadExec w p u r v

/-- The single generic compilation contract (Holzer, Theorem 6).
A Unit-returning program gives precisely the requested single
normal exit. Bool returns support distinct accept/reject exits. -/
def HeadCompileStatement : Prop :=
  ∀ (k : ℕ) (ρ : Type) [Fintype ρ] (p : HeadProg k ρ),
    ∃ C : HeadCompiled k ρ, HeadCompiledCorrect p C

/-- Make a machine that accepts exactly at the exit returning true. -/
def headAcceptMachine {k : ℕ} (C : HeadCompiled k Bool) :
    HolzerMachine Bool k C.states :=
  ⟨C.entry,{C.exit true},C.instr⟩

/-- Translate a unit-returning head program into a machine with one accepting exit. -/
def headUnitMachine {k : ℕ} (C : HeadCompiled k Unit) :
    HolzerMachine Bool k C.states :=
  ⟨C.entry,{C.exit ()},C.instr⟩

/-- Helper to prove, not a separate assumed compilation principle. -/
def HeadUniformPathStatement : Prop :=
  ∀ (k q : ℕ) (H : HolzerMachine Bool k q) (w : List Bool)
    (z : HolzerConfig k q w.length),
    (∃ t, HolzerRun (HolzerUniformExecution H) w t z) ↔
      Relation.ReflTransGen (HeadLocal H.instruction w)
        (HolzerInitial H.start) z

/-- Consequence of HeadCompiledCorrect and HeadUniformPathStatement. -/
def HeadCompiledAcceptStatement : Prop :=
  ∀ (k : ℕ) (p : HeadProg k Bool) (C : HeadCompiled k Bool),
    HeadCompiledCorrect p C → ∀ w : List Bool,
      HolzerUniformAccepts (headAcceptMachine C) w ↔
        ∃ v, HeadExec w p (headOrigin k w.length) true v

end Agafonov.Holzer
