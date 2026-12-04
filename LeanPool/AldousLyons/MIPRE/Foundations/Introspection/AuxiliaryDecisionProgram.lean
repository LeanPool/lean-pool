/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Cost.FiniteChoice
public import LeanPool.AldousLyons.MIPRE.Foundations.Cost.FiniteEncoding
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.ClockedSourceChecks
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryHidingNextProgram
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryHidingBoundaryProgram
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.SourcePaddingQueryProg
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.Types

/-! # The uniform auxiliary decision kernel

The finite type labels choose programs, including the fixed-depth hiding
scans. Source descriptions, the shared unary clock, dimensions and answer
bytes remain runtime data. Pauli arithmetic and conversion are supplied by
their separately verified uniform programs.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDecision
open Cost Cost.PolyTimeFun AuxiliaryProgram CL.Detyping.Program
variable {P : Type*} [Fintype P] [DecidableEq P] [SizedEncoding P] {ℓ : ℕ}

/-- An auxiliary or Pauli question type together with its raw answer. -/
abbrev Endpoint (P : Type*) (ℓ : ℕ) := QuestionType P ℓ × BitStr
/-- The three unary dimensions supplied to the Pauli parser. -/
abbrev Parameters := Unary × Unary × Unary
/-- The register width, original cutoff, source dimension, and source decider, with Pauli
dimensions. -/
abbrev Bounds := (ℕ × ℕ × ℕ × Prog) × Parameters
/-- The source context and parameters followed by the two typed answers. -/
abbrev Input (P : Type*) (ℓ : ℕ) :=
  (AuxiliarySource.Context × Bounds) × Endpoint P ℓ × Endpoint P ℓ

/-- Read the clocked source context. -/
def context : PolyTimeFun (Input P ℓ) AuxiliarySource.Context := fst.comp fst
/-- Read the width, cutoff, dimension, and decider fields. -/
def bounds : PolyTimeFun (Input P ℓ) (ℕ × ℕ × ℕ × Prog) := fst.comp (snd.comp fst)
/-- Read the three unary parameters for the embedded Pauli parser. -/
def pauliParameters : PolyTimeFun (Input P ℓ) Parameters := snd.comp (snd.comp fst)
/-- Read the padded register width. -/
def width : PolyTimeFun (Input P ℓ) ℕ := fst.comp bounds
/-- Read the original game's answer bound. -/
def originalBound : PolyTimeFun (Input P ℓ) ℕ := fst.comp (snd.comp bounds)
/-- Read the dimension of the original source register. -/
def sourceDim : PolyTimeFun (Input P ℓ) ℕ := fst.comp (snd.comp (snd.comp bounds))
/-- Read the source decider program. -/
def sourceDecider : PolyTimeFun (Input P ℓ) Prog := snd.comp (snd.comp (snd.comp bounds))
/-- Read the first question type and its raw answer. -/
def left : PolyTimeFun (Input P ℓ) (Endpoint P ℓ) := fst.comp snd
/-- Read the second question type and its raw answer. -/
def right : PolyTimeFun (Input P ℓ) (Endpoint P ℓ) := snd.comp snd
/-- Read the first question type. -/
def leftType : PolyTimeFun (Input P ℓ) (QuestionType P ℓ) := fst.comp left
/-- Read the second question type. -/
def rightType : PolyTimeFun (Input P ℓ) (QuestionType P ℓ) := fst.comp right
/-- Read the first endpoint's answer bits. -/
def leftBits : PolyTimeFun (Input P ℓ) BitStr := snd.comp left
/-- Read the second endpoint's answer bits. -/
def rightBits : PolyTimeFun (Input P ℓ) BitStr := snd.comp right
/-- Exchange the two endpoints without changing the shared resource fields. -/
def swap : PolyTimeFun (Input P ℓ) (Input P ℓ) := fst.pair (right.pair left)

omit [Fintype P] [DecidableEq P] in
@[simp] theorem swap_apply (ctx : AuxiliarySource.Context) (b : Bounds)
    (a d : Endpoint P ℓ) : swap ((ctx,b),a,d) = ((ctx,b),d,a) := rfl

/-- Decode the first two candidate fields of the right-endpoint answer. -/
def rightPair : PolyTimeFun (Input P ℓ) (BitStr × BitStr) :=
  DynamicParser.pairParts.comp (rightBits.pair width)
/-- Decode the three candidate fields of the left-endpoint answer. -/
def leftTriple : PolyTimeFun (Input P ℓ) (BitStr × BitStr × BitStr) :=
  DynamicParser.tripleParts.comp (leftBits.pair width)
/-- Decode the three candidate fields of the right-endpoint answer. -/
def rightTriple : PolyTimeFun (Input P ℓ) (BitStr × BitStr × BitStr) :=
  DynamicParser.tripleParts.comp (rightBits.pair width)

/-- Pauli format validation is delegated to its field-aware parser. -/
def formatKind : QuestionType P ℓ → Fin 4
  | .inl _ => 0
  | .inr (.introspect, _) | .inr (.sample, _) => 1
  | .inr (.read, _) => 2
  | .inr (.hide _, _) => 3

/-- Select the left-answer format test for the route's question kind. -/
def formatBranch (tag : Fin 4) : PolyTimeFun (Input P ℓ) Bool :=
  match tag.val with
  | 0 => const true
  | 1 => DynamicParser.pairCheck.comp (leftBits.pair (width.pair originalBound))
  | 2 => (DynamicParser.tripleCheck false).comp (leftBits.pair (width.pair originalBound))
  | _ => (DynamicParser.tripleCheck true).comp (leftBits.pair (width.pair width))

/-- Run the applicable auxiliary answer-format check. -/
def format : PolyTimeFun (Input P ℓ) Bool :=
  choose ((finiteFunction formatKind).comp leftType) formatBranch (const false)

omit [DecidableEq P] in
theorem format_apply (x : Input P ℓ) :
    format x = match leftType x with
      | .inl _ => true
      | .inr (.introspect, _) | .inr (.sample, _) =>
          decide (AnswerParser.pairValid (width x) (originalBound x) (leftBits x))
      | .inr (.read, _) =>
          decide (AnswerParser.tripleValid (width x) (originalBound x) false (leftBits x))
      | .inr (.hide _, _) =>
          decide (AnswerParser.tripleValid (width x) (width x) true (leftBits x)) := by
  simp only [format, choose_apply, comp_apply, finiteFunction_apply]
  rcases ht : leftType x with p | ⟨t,w⟩
  · rfl
  · cases t <;> simp [formatKind, formatBranch, DynamicParser.pairCheck_apply,
      DynamicParser.tripleCheck_apply]

/-- Replace the player's role while retaining the common clock and source. -/
def contextWith (role : PolyTimeFun (Input P ℓ) Bool) :
    PolyTimeFun (Input P ℓ) AuxiliarySource.Context :=
  (AuxiliarySource.budget.comp context).pair ((AuxiliarySource.source.comp context).pair
    ((AuxiliarySource.index.comp context).pair (role.pair
      ((AuxiliarySource.level.comp context).pair (AuxiliarySource.inputPrefix.comp context)))))

/-- Collect the source index, bounds, dimension, and answers used by source checks. -/
def guardFields : PolyTimeFun (Input P ℓ) SourceCompiler.GuardInput :=
  (AuxiliarySource.index.comp context).pair (width.pair (originalBound.pair
    (sourceDim.pair (leftBits.pair rightBits))))

/-- Each directed auxiliary edge has one rule, a role and an optional hiding level. -/
def route (X Z : P) : QuestionType P ℓ × QuestionType P ℓ → Fin 8 × Bool × Option (Fin ℓ)
  | (.inl p, .inr (.sample, w)) => if p = Z then (0,w,none) else (7,w,none)
  | (.inr (.introspect,w), .inr (.sample,v)) => if w = v then (1,w,none) else (7,w,none)
  | (.inr (.introspect,w), .inr (.read,v)) => if w = v then (2,w,none) else (7,w,none)
  | (.inr (.hide k,w), .inr (.read,v)) =>
      if w = v ∧ k.val + 1 = ℓ then (3,w,none) else (7,w,none)
  | (.inr (.hide k,w), .inr (.hide j,v)) =>
      if w = v ∧ k.val + 1 = j.val then (4,w,some k) else (7,w,none)
  | (.inl p, .inr (.hide k,w)) => if p = X ∧ k.val = 0 then (5,w,none) else (7,w,none)
  | (.inr (.introspect,false), .inr (.introspect,true)) => (6,false,none)
  | _ => (7,false,none)

/-- Compute the auxiliary edge's rule tag, role, and optional hiding level. -/
def metadata (X Z : P) : PolyTimeFun (Input P ℓ) (Fin 8 × Bool × Option (Fin ℓ)) :=
  (finiteFunction (route X Z)).comp (leftType.pair rightType)

/-- Select the clocked source context for the role chosen by the edge. -/
def sourceContext (X Z : P) : PolyTimeFun (Input P ℓ) AuxiliarySource.Context :=
  contextWith (fst.comp (snd.comp (metadata X Z)))

/-- Compare adjacent hiding answers at the selected level, when a level was supplied. -/
def nextBranch (U : ClockedUniversalMachine) (X Z : P) (k : Option (Fin ℓ)) :
    PolyTimeFun (Input P ℓ) Bool :=
  match k with
  | none => const true
  | some k => (AuxiliaryHiding.check (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U) k.val).comp
        ((sourceContext X Z).pair (leftTriple.pair rightTriple))

/-- Dispatch the selected auxiliary comparison on the two answers. -/
def branch (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (tag : Fin 8) : PolyTimeFun (Input P ℓ) Bool :=
  match tag.val with
  | 0 => equal project (fst.comp rightPair)
  | 1 => (ClockedSourceChecks.sampling U).comp
      ((AuxiliarySource.budget.comp context).pair ((AuxiliarySource.source.comp context).pair
        ((const ℓ).pair ((fst.comp (snd.comp (metadata X Z))).pair guardFields))))
  | 2 => readingCheck.comp guardFields
  | 3 => (AuxiliaryBoundary.last (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U) ℓ).comp
        ((sourceContext X Z).pair (leftTriple.pair
          ((fst.comp rightTriple).pair (fst.comp (snd.comp rightTriple)))))
  | 4 => choose (snd.comp (snd.comp (metadata X Z))) (nextBranch U X Z) (const true)
  | 5 => (AuxiliaryBoundary.first (SourcePadding.Program.factorFromContext U)
      (SourcePadding.Program.matrixFromContext U)).comp
        ((sourceContext X Z).pair (project.pair rightTriple))
  | 6 => (ClockedSourceChecks.cross U).comp
      ((AuxiliarySource.budget.comp context).pair (sourceDecider.pair guardFields))
  | _ => const true

/-- The complete directed auxiliary program, including the source game call. -/
def directed (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) : PolyTimeFun (Input P ℓ) Bool :=
  choose (fst.comp (metadata X Z)) (branch U X Z project) (const true)

theorem directed_apply (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (x : Input P ℓ) :
    directed U X Z project x = branch U X Z project (route X Z (leftType x,rightType x)).1 x := by
  simp only [directed, choose_apply, comp_apply, fst_apply, metadata, finiteFunction_apply,
    pair_apply]

/-- Both orientations and exact same-type byte consistency are checked.
The Pauli predicate and its format checks are conjoined by the caller. -/
def check (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) : PolyTimeFun (Input P ℓ) Bool :=
  andCheck format (andCheck (format.comp swap)
    (andCheck (ite (equal leftType rightType) (equal leftBits rightBits) (const true))
      (andCheck (directed U X Z project) ((directed U X Z project).comp swap))))

theorem check_iff (U : ClockedUniversalMachine) (X Z : P)
    (project : PolyTimeFun (Input P ℓ) BitStr) (x : Input P ℓ) :
    check U X Z project x = true ↔ format x = true ∧ format (swap x) = true ∧
      (leftType x = rightType x → leftBits x = rightBits x) ∧
      directed U X Z project x = true ∧ directed U X Z project (swap x) = true := by
  simp only [check, andCheck_iff, comp_apply, PolyTimeFun.ite_apply, const_apply]
  simp only [equal, ap₂_apply, comp_apply, encoded_apply, treeEq_apply,
    encode_injective.eq_iff, decide_eq_true_eq]
  by_cases h : leftType x = rightType x <;> simp [h]

end MIPRE.Introspection.AuxiliaryDecision
end

end
