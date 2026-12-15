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
public import LeanPool.AldousLyons.MIPRE.Background.QLD.PauliAnswerCoding
public import LeanPool.AldousLyons.MIPRE.Background.QLD.PauliBranchPrograms
public import LeanPool.AldousLyons.MIPRE.Background.QLD.PauliArithmeticPrograms
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.FieldQuestionProg

/-! # The uniform Boolean Pauli decision program

Both answers undergo the exact type-directed parser. A faithful finite type
route chooses consistency or one of the seven arithmetic rules. The finite
Magic Square metadata contains only type indices; field arithmetic, answer
tables and polynomial coefficients are processed by uniform programs.
-/

@[expose] public section

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryLinear
  Introspection.PauliStageProgram Introspection.FieldLineCheck
  Introspection.FieldGammaProgram PauliArithmeticProgram
open LCS.MagicSquare

/-- One question type, its field coordinates, and the bits of its answer. -/
abbrev Payload := Ty × Fields × BitStr
/-- Shared field parameters followed by the two question-and-answer payloads. -/
abbrev Input := Parameters × Payload × Payload

/-- Read the common field and dimension parameters. -/
def params : PolyTimeFun Input Parameters := fst
/-- Read the bit width of one encoded field element. -/
def width : PolyTimeFun Input Unary := fst.comp params
/-- Read the number of coordinates in each field vector. -/
def dim : PolyTimeFun Input Unary := snd.comp (snd.comp params)
/-- Read the two payloads in their original player order. -/
def endpoints : PolyTimeFun Input (Payload × Payload) := snd
/-- Read the question types used to select the branch. -/
def endpointTypes : PolyTimeFun Input (Ty × Ty) :=
  (fst.comp (fst.comp endpoints)).pair (fst.comp (snd.comp endpoints))
/-- Compute the test index, orientation and basis from the two question types. -/
def route : PolyTimeFun Input PauliBranchProgram.Route :=
  PauliBranchProgram.routeProg.comp endpointTypes
/-- Read the basis index chosen by the router. -/
def basis : PolyTimeFun Input ℕ := fst.comp (snd.comp (snd.comp route))
/-- Put the two payloads in the branch's expected order. -/
def oriented : PolyTimeFun Input (Payload × Payload) :=
  PauliBranchProgram.orientProg.comp ((fst.comp (snd.comp route)).pair endpoints)
/-- Read the first payload after orientation normalization. -/
def left : PolyTimeFun Input Payload := fst.comp oriented
/-- Read the second payload after orientation normalization. -/
def right : PolyTimeFun Input Payload := snd.comp oriented
/-- Read the first payload's field registers. -/
def leftFields : PolyTimeFun Input Fields := fst.comp (snd.comp left)
/-- Read the second payload's field registers. -/
def rightFields : PolyTimeFun Input Fields := fst.comp (snd.comp right)
/-- Read the first player's encoded answer after normalization. -/
def leftBits : PolyTimeFun Input BitStr := snd.comp (snd.comp left)
/-- Read the second player's encoded answer after normalization. -/
def rightBits : PolyTimeFun Input BitStr := snd.comp (snd.comp right)
/-- Validate the first answer against its oriented question type and parse its rows. -/
def leftParser : PolyTimeFun Input (Bool × List BitStr) :=
  PauliAnswerProgram.parser.comp ((fst.comp left).pair
    (dim.pair (width.pair ((const (unary 1)).pair leftBits))))
/-- Validate the second answer against its oriented question type and parse its rows. -/
def rightParser : PolyTimeFun Input (Bool × List BitStr) :=
  PauliAnswerProgram.parser.comp ((fst.comp right).pair
    (dim.pair (width.pair ((const (unary 1)).pair rightBits))))
/-- The first answer's rows after parsing. -/
def leftRows : PolyTimeFun Input (List BitStr) := snd.comp leftParser
/-- The second answer's rows after parsing. -/
def rightRows : PolyTimeFun Input (List BitStr) := snd.comp rightParser
/-- The first encoded field value, or an empty row when none was supplied. -/
def leftValue : PolyTimeFun Input BitStr := (nthD [] 0).comp leftRows

/-- Read the first bit of the indexed row, using false for a missing row or bit. -/
def bitAt : PolyTimeFun (ℕ × List BitStr) Bool :=
  (nthD false 0).comp (ArrayProg.getD [])

/-- The two-input equality test on Boolean values. -/
def boolEq : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 == p.2)
/-- The two-input conjunction gate. -/
def boolAnd : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 && p.2)
/-- The two-input disjunction gate. -/
def boolOr : PolyTimeFun (Bool × Bool) Bool := finiteFunction (fun p => p.1 || p.2)
/-- The one-input negation gate. -/
def boolNot : PolyTimeFun Bool Bool := finiteFunction (! ·)

/-- Select the point from the first payload in the routed basis. -/
def point : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.selectedPoint.comp (basis.pair leftFields)
/-- Select the line origin from the second payload in the routed basis. -/
def origin : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.selectedPoint.comp (basis.pair rightFields)
/-- Select the scalar probe from the second payload in the routed basis. -/
def scalar : PolyTimeFun Input BitStr :=
  Introspection.FieldQuestionProgram.selectedScalar.comp (basis.pair rightFields)
/-- Decode the second payload's axis seed as a direction vector. -/
def axis : PolyTimeFun Input (List BitStr) :=
  Introspection.FieldQuestionProgram.axisDirectionProg.comp
    (params.pair (seed.comp rightFields))

/-- Check that the encoded answers agree in the equal-question branch. -/
def consistency : PolyTimeFun Input Bool := ap₂ ArrayProg.eqBits leftBits rightBits
/-- Check that the axis-line answer agrees with the value at the selected point. -/
def axisCheck : PolyTimeFun Input Bool :=
  lineCheckProg.comp ((width.pair (origin.pair (axis.pair point))).pair
    (rightRows.pair leftValue))
/-- Check that the diagonal-line answer agrees with the value at the selected point. -/
def diagonalCheck : PolyTimeFun Input Bool :=
  lineCheckProg.comp ((width.pair (origin.pair ((direction.comp rightFields).pair point))).pair
    (rightRows.pair leftValue))
/-- Check the point value against the corresponding entry in the full answer table. -/
def tableCheck : PolyTimeFun Input Bool :=
  fullAnswerCheckProg.comp ((width.pair (point.pair rightRows)).pair leftValue)

/-- All commutation and Magic Square rules use the omega tuple at the right,
distinguished endpoint after the orientation normalization. -/
def gamma : PolyTimeFun Input Bool :=
  gammaProg.comp (width.pair
    ((zip.comp ((pointX.comp rightFields).pair (pointZ.comp rightFields))).pair
      ((scalarX.comp rightFields).pair (scalarZ.comp rightFields))))
/-- Apply the second payload's scalar probe to the first field answer. -/
def probe : PolyTimeFun Input Bool :=
  probeProg.comp (width.pair (leftValue.pair scalar))
/-- The first bit from the parsed first answer, defaulting to false. -/
def leftBit : PolyTimeFun Input Bool := bitAt.comp ((const 0).pair leftRows)
/-- The first bit from the parsed second answer, defaulting to false. -/
def rightBit : PolyTimeFun Input Bool := bitAt.comp ((const 0).pair rightRows)

/-- On the tested commutation branch, compare the first bit to the selected paired bit. -/
def pairCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr gamma (ap₂ boolEq leftBit (bitAt.comp (basis.pair rightRows)))
/-- On the tested commutation branch, compare the scalar probe with the second bit. -/
def probeCheck : PolyTimeFun Input Bool := ap₂ boolOr gamma (ap₂ boolEq probe rightBit)

/-- Read incidence, required parity and cell index for a Magic Square constraint-variable pair. -/
def magicInfo : Ty × Ty → Bool × Bool × ℕ
  | (.con i, .var j) => (decide (j ∈ layout.V i), bit (game.b i), (cellIdx i j).val)
  | _ => (false, false, 0)

/-- Read the oriented question types for the Magic Square lookup. -/
def magicTypes : PolyTimeFun Input (Ty × Ty) := (fst.comp left).pair (fst.comp right)
/-- Compute the finite Magic Square lookup in the bit-cost model. -/
def magicMetadata : PolyTimeFun Input (Bool × Bool × ℕ) :=
  (finiteFunction magicInfo).comp magicTypes
/-- Compute the sum of three bits in the two-element field. -/
def parityProg : PolyTimeFun (Bool × Bool × Bool) Bool :=
  finiteFunction (fun p => bit ((ofBool p.1 : ZMod 2) + ofBool p.2.1 + ofBool p.2.2))
/-- Compute the parity of the three bits in the constraint answer. -/
def leftParity : PolyTimeFun Input Bool :=
  parityProg.comp ((bitAt.comp ((const 0).pair leftRows)).pair
    ((bitAt.comp ((const 1).pair leftRows)).pair (bitAt.comp ((const 2).pair leftRows))))
/-- On the active Magic Square branch, check incidence, parity and the shared bit. -/
def magicCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr (boolNot.comp gamma)
    (ap₂ boolAnd (fst.comp magicMetadata)
      (ap₂ boolAnd (ap₂ boolEq leftParity (fst.comp (snd.comp magicMetadata)))
        (ap₂ boolEq (bitAt.comp ((snd.comp (snd.comp magicMetadata)).pair leftRows)) rightBit)))

/-- Identify the two basis-variable pairs used by the Magic Square probes. -/
def probeEligible : Ty × Ty → Bool
  | (.point .X, .var j) => decide (j = v 0)
  | (.point .Z, .var j) => decide (j = v 4)
  | _ => false

/-- On the active probe branch, enforce eligibility and equality of the two probe bits. -/
def magicProbeCheck : PolyTimeFun Input Bool :=
  ap₂ boolOr (boolNot.comp gamma)
    (ap₂ boolAnd ((finiteFunction probeEligible).comp magicTypes) (ap₂ boolEq probe rightBit))

/-- Assemble the predicates in the exact order used by the route index. -/
def checks : PolyTimeFun Input (List Bool) :=
  cons consistency (cons axisCheck (cons diagonalCheck (cons tableCheck
    (cons pairCheck (cons probeCheck (cons magicCheck (cons magicProbeCheck (const []))))))))

/-- Validate both answer formats and execute the selected predicate. -/
def program : PolyTimeFun Input Bool :=
  PauliBranchProgram.formatGuard.comp ((fst.comp leftParser).pair
    ((fst.comp rightParser).pair (PauliBranchProgram.selectProg.comp (route.pair checks))))

theorem program_apply (input : Input) : program input =
    ((leftParser input).1 && (rightParser input).1 &&
      [consistency input, axisCheck input, diagonalCheck input, tableCheck input,
        pairCheck input, probeCheck input, magicCheck input, magicProbeCheck input].getD
          (route input).1 true) := by
  simp only [program, comp_apply, pair_apply, fst_apply,
    PauliBranchProgram.formatGuard_apply, PauliBranchProgram.selectProg_apply,
    checks, cons_apply, const_apply]

end MIPRE.QLD.PauliBooleanProgram
end

end
