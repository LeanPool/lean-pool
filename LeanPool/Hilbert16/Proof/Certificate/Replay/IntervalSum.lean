/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun, Lean Pool contributors
-/

module

public import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public meta import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure

/-!
# Kernel checks for interval evaluation

The summands are checked separately with their common exponential already evaluated.
This keeps the kernel from repeating the exponential and expanding the entire sum
when it verifies one closed computation.
-/

@[expose] public section

namespace Hilbert16.Certificate.Replay
open IntervalProgram TemplateProgram

/-- Assemble checked entries in the original order of the finite index. -/
theorem list_cons {n : ℕ} (f : Fin (n + 1) → ScaledInterval)
    (head : ScaledInterval) (tail : List ScaledInterval)
    (hh : f 0 = head) (ht : List.ofFn (fun i : Fin n ↦ f i.succ) = tail) :
    List.ofFn f = head :: tail := by
  rw [List.ofFn_succ, hh, ht]

/-- A finite sum with no terms has an empty list of summands. -/
theorem list_empty (f : Fin 0 → ScaledInterval) : List.ofFn f = [] :=
  List.ofFn_zero

/-- Substitute exact exponential and summand computations into the interval evaluator. -/
theorem evalF_of_summands (Z E Y : ScaledInterval) (derivative : Bool)
    (terms : List ScaledInterval)
    (he : expInterval Z = E)
    (ht : List.ofFn (fun i : Fin 49 ↦
      summand aInterval E (coefficientInterval i) (exponentInterval i) derivative) = terms)
    (hy : mul (terms.foldl add (if derivative then mul gammaInterval aInterval else gammaInterval))
      (expInterval (mul aInterval Z)) = Y) :
    evalF 49 aInterval gammaInterval coefficientInterval exponentInterval Z derivative = Y := by
  unfold evalF
  rw [he]
  have fold :
      (List.ofFn (fun i : Fin 49 ↦ (coefficientInterval i, exponentInterval i))).foldl
          (fun total p ↦ add total (summand aInterval E p.1 p.2 derivative))
          (if derivative then mul gammaInterval aInterval else gammaInterval) =
        terms.foldl add (if derivative then mul gammaInterval aInterval else gammaInterval) := by
    rw [← List.foldl_map, List.map_ofFn]
    change (List.ofFn (fun i : Fin 49 ↦
      summand aInterval E (coefficientInterval i) (exponentInterval i) derivative)).foldl _ _ = _
    rw [ht]
  exact congrArg (fun total ↦ mul total (expInterval (mul aInterval Z))) fold |>.trans hy

/-- Extract the sign from checked evaluations at a point and its reflection. -/
theorem sign_of_evaluations (Z positive negative : ScaledInterval) (derivative : Bool)
    (sign : Option ℤ)
    (hp : evalF 49 aInterval gammaInterval coefficientInterval exponentInterval Z derivative =
      positive)
    (hn : evalF 49 aInterval gammaInterval coefficientInterval exponentInterval
      (neg Z) derivative = negative)
    (hs : strictSign (if derivative then add positive negative else sub positive negative) =
      sign) :
    strictSign (witnessH Z derivative) = sign := by
  unfold witnessH evalH
  rw [hp, hn]
  exact hs

open Lean Meta Elab Tactic

meta section

private def intervalExpr (interval : ScaledInterval) : Expr :=
  mkAppN (mkConst ``Prod.mk [0, 0]) #[
    mkConst ``Int, mkConst ``Int, mkIntLit interval.1, mkIntLit interval.2]

private def kernelEquality (input output : Expr) : MetaM Expr := do
  mkAuxTheorem (← mkEq input output) (← mkEqRefl output)

private def indexExpr (size index : Nat) : MetaM Expr :=
  mkAppM ``Fin.ofNat #[mkNatLit size, mkNatLit index]

private def boolExpr (value : Bool) : Expr :=
  mkConst (if value then ``Bool.true else ``Bool.false)

private def checkedList (function : Expr) (entries : Array ScaledInterval) :
    MetaM (Expr × Expr) := do
  let mut suffixFunctions := #[function]
  for index in [:entries.size] do
    let size := entries.size - (index + 1)
    let current := suffixFunctions.back!
    let tail ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit size)) fun indexExpr => do
      let successor := mkApp2 (mkConst ``Fin.succ) (mkNatLit size) indexExpr
      mkLambdaFVars #[indexExpr] (mkApp current successor)
    suffixFunctions := suffixFunctions.push tail
  let type := mkConst ``ScaledInterval
  let mut list := mkApp (mkConst ``List.nil [0]) type
  let mut proof := mkApp (mkConst ``list_empty) suffixFunctions.back!
  for size in [:entries.size] do
    let index := entries.size - (size + 1)
    let entry := intervalExpr entries[index]!
    let head ← kernelEquality (mkApp function (← indexExpr entries.size index)) entry
    proof := mkAppN (mkConst ``list_cons)
      #[mkNatLit size, suffixFunctions[index]!, entry, list, head, proof]
    list := mkApp3 (mkConst ``List.cons [0]) type entry list
  return (list, proof)

private def checkedPoint (point : ScaledInterval) (pointExpr : Expr) (derivative : Bool) :
    MetaM (ScaledInterval × Expr) := do
  let exponential := expInterval point
  let exponentialExpr := intervalExpr exponential
  let exponentialProof ← kernelEquality (mkApp (mkConst ``expInterval) pointExpr) exponentialExpr
  let mode := boolExpr derivative
  let termFunction ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 49)) fun index => do
    let c := mkApp (mkConst ``coefficientInterval) index
    let b := mkApp (mkConst ``exponentInterval) index
    mkLambdaFVars #[index] (mkAppN (mkConst ``summand)
      #[mkConst ``aInterval, exponentialExpr, c, b, mode])
  let terms := Array.ofFn (fun index : Fin 49 ↦
    summand aInterval exponential (coefficientInterval index) (exponentInterval index) derivative)
  let (termsExpr, termsProof) ← checkedList termFunction terms
  let initialExpr := if derivative then mkApp2 (mkConst ``mul)
    (mkConst ``gammaInterval) (mkConst ``aInterval) else mkConst ``gammaInterval
  let foldExpr := mkAppN (mkConst ``List.foldl [0, 0])
    #[mkConst ``ScaledInterval, mkConst ``ScaledInterval,
      mkConst ``add, initialExpr, termsExpr]
  let outerExpr := mkApp (mkConst ``expInterval)
    (mkApp2 (mkConst ``mul) (mkConst ``aInterval) pointExpr)
  let value := evalF 49 aInterval gammaInterval coefficientInterval
    exponentInterval point derivative
  let valueExpr := intervalExpr value
  let valueProof ← kernelEquality (mkApp2 (mkConst ``mul) foldExpr outerExpr) valueExpr
  return (value, mkAppN (mkConst ``evalF_of_summands)
    #[pointExpr, exponentialExpr, valueExpr, mode, termsExpr,
      exponentialProof, termsProof, valueProof])

private def checkedSign (point : ScaledInterval) (pointExpr : Expr) (derivative : Bool) :
    MetaM (Int × Expr) := do
  let (positive, hp) ← checkedPoint point pointExpr derivative
  let (negative, hn) ← checkedPoint (neg point) (mkApp (mkConst ``neg) pointExpr) derivative
  let combine := if derivative then add else sub
  let accumulated := mkApp2 (mkConst (if derivative then ``add else ``sub))
    (intervalExpr positive) (intervalExpr negative)
  let some sign := strictSign (combine positive negative)
    | throwError "the computed interval has no strict sign"
  let signExpr := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Int) (mkIntLit sign)
  let hs ← kernelEquality (mkApp (mkConst ``strictSign) accumulated) signExpr
  return (sign, mkAppN (mkConst ``sign_of_evaluations)
    #[pointExpr, intervalExpr positive, intervalExpr negative, boolExpr derivative,
      signExpr, hp, hn, hs])

end

/-- The two endpoint signs and the full derivative sign for one original bracket. -/
def BracketSigns (index : Fin 183) : Prop :=
  ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
    strictSign (witnessH (leftInterval index) false) = some (-sign) ∧
    strictSign (witnessH (rightInterval index) false) = some sign ∧
    strictSign (witnessH ((leftInterval index).1, (rightInterval index).2) true) = some sign

/-- Combine the three independent sign checks for one bracket. -/
theorem bracket_signs_of_points (index : Fin 183) (sign : ℤ)
    (hs : sign = 1 ∨ sign = -1)
    (left : strictSign (witnessH (leftInterval index) false) = some (-sign))
    (right : strictSign (witnessH (rightInterval index) false) = some sign)
    (derivative : strictSign (witnessH ((leftInterval index).1, (rightInterval index).2) true) =
      some sign) : BracketSigns index :=
  ⟨sign, hs, left, right, derivative⟩

/-- Check one bracket using the original endpoints and their outward hull. -/
elab "check_bracket_signs " index:num : tactic => do
  let number := index.getNat
  if number ≥ 183 then
    throwError "bracket index out of range"
  let bracket := Fin.ofNat 183 number
  let bracketExpr ← indexExpr 183 number
  let lower := leftInterval bracket
  let upper := rightInterval bracket
  let lowerExpr := mkApp (mkConst ``leftInterval) bracketExpr
  let upperExpr := mkApp (mkConst ``rightInterval) bracketExpr
  let hull := (lower.1, upper.2)
  let hullExpr := mkAppN (mkConst ``Prod.mk [0, 0]) #[
    mkConst ``Int, mkConst ``Int, mkProj ``Prod 0 lowerExpr, mkProj ``Prod 1 upperExpr]
  let goal ← getMainGoal
  goal.withContext do
    let (_, hl) ← checkedSign lower lowerExpr false
    let (sign, hr) ← checkedSign upper upperExpr false
    let (_, hd) ← checkedSign hull hullExpr true
    let signed := mkIntLit sign
    let positive ← mkEq signed (mkIntLit 1)
    let negative ← mkEq signed (mkIntLit (-1))
    let hs ← mkDecideProof (mkApp2 (mkConst ``Or) positive negative)
    goal.assign (mkAppN (mkConst ``bracket_signs_of_points)
      #[bracketExpr, signed, hs, hl, hr, hd])
  replaceMainGoal []

/-- Check the derivative sign at the singleton origin interval. -/
elab (name := checkOriginSign) "check_origin_sign" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let (_, proof) ← checkedSign (0, 0) (intervalExpr (0, 0)) true
    goal.assign proof
  replaceMainGoal []

end Hilbert16.Certificate.Replay
