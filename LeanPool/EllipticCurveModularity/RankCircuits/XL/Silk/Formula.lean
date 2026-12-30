/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Read

/-!
# Silk prover: reading propositions
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

/-- The type of subfields of `F`. -/
abbrev Subs (F : Type*) [Field F] := Subfield F

meta section
open Lean Meta

/-- Tests whether the type `t` is the type of subfields of the current field. -/
def isSubfield (t : Expr) : Asm Bool := do
  equalTypes t ((← read).atF ``Subs)

/-- The wire for a membership proposition, handling spans and subfields and otherwise treating it as
atomic. -/
def membership (p α β s x : Expr) : Asm Wire := do
  unless ← isField α do return ← prop p
  if ← isSpan β then
    return ← mem (← readEl x) (← readSpan s)
  if ← isSubfield β then
    let k ← reuse s
    let y ← readEl x
    let w ← mem y (← sField k)
    return w.convert p (← app ``mem_subfield #[k,y.val])
  prop p

/-- Reads a natural number literal from an expression, if it is one. -/
def simpleNat? (e : Expr) : Option Nat :=
  match_expr e with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | Nat.zero => some 0
  | Zero.zero _ _ => some 0
  | One.one _ _ => some 1
  | _ => e.rawNatLit?

/-- The wire for an inequality `≤` or `<` between spans, naturals or subfields. -/
def order (p α x y : Expr) (strict : Bool) : Asm Wire := do
  if ← isSpan α then
    let a ← readSpan x
    let b ← readSpan y
    let w ← le a b
    if strict then return ← both w (← le b a).neg else return w
  if (simpleNat? x == some (if strict then 0 else 1)) && (← isNat α) then
    return ← pos (← readNat y)
  if !strict && (← isSubfield α) then
    let k ← reuse x
    let l ← reuse y
    return (← le (← sField k) (← sField l)).convert p
      (← app ``subfieldLe #[k,l])
  prop p

/-- The wire for an equality between spans, field elements or a natural number and zero. -/
def eqGate (p α x y : Expr) : Asm Wire := do
  if ← isSpan α then return ← sEq (← readSpan x) (← readSpan y)
  if ← isField α then return ← eEq (← readEl x) (← readEl y)
  if simpleNat? y == some 0 && (← isNat α) then
    let n ← readNat x
    return (← pos n).neg.convert p (mkApp (mkConst ``zeroNat) n)
  prop p

/-- Whether `α` is a field and `i` is the field of the current fiber. -/
def same (α i : Expr) : Asm Bool := do
  return (← isField α) && (← equalTypes i (← read).field)

/-- Bounded recursion implementing `formula`; the first argument limits the depth. -/
def formulaAux (recursionLimit : Nat) (p : Expr) : Asm Wire :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if let some w := (← get).cache.prop[p]? then return w
    let w ← Core.withIncRecDepth do
      if let .forallE _ a b _ := p then
        if !b.hasLooseBVars && (← isProp a) then
          return ← arrow (← formulaAux bound a) (← formulaAux bound b)
        else return ← prop p
      match_expr p with
      | True => truth
      | False => falsity
      | And a b => both (← formulaAux bound a) (← formulaAux bound b)
      | Or a b => either (← formulaAux bound a) (← formulaAux bound b)
      | Not a => return (← formulaAux bound a).neg
      | Iff a b => iffGate (← formulaAux bound a) (← formulaAux bound b)
      | Membership.mem α β _ s x => membership p α β s x
      | Eq α x y => eqGate p α x y
      | f@Ne α x y =>
        let e := mkApp3 (mkConst ``Eq f.constLevels!) α x y
        return (← eqGate e α x y).neg
      | LE.le α _ x y => order p α x y false
      | GE.ge α _ x y => order p α y x false
      | LT.lt α _ x y => order p α x y true
      | GT.gt α _ x y => order p α y x true
      | Box α i r =>
        if ← same α i then box (← readSpan r) else prop p
      | Over α i r x =>
        if ← same α i then over (← readSpan r) (← readSpan x) else prop p
      | Pocket α i r x =>
        if ← same α i then pocket (← readSpan r) (← readSpan x) else prop p
      | UnitAt α i r x =>
        if ← same α i then unit (← readSpan r) (← readEl x) else prop p
      | Local α i r x =>
        if ← same α i then localAt (← readSpan r) (← readSpan x) else prop p
      | PrimeAt α i r x =>
        if ← same α i then prime (← readSpan r) (← readSpan x) else prop p
      | Safe α i r =>
        if ← same α i then safe (← readSpan r) else prop p
      | MaxAt α i r x =>
        if ← same α i then maxAt (← readSpan r) (← readSpan x) else prop p
      | Noeth α i r x =>
        if ← same α i then noeth (← readSpan r) (← readSpan x) else prop p
      | _ => if let some q ← step? p then formulaAux bound q else prop p
    modifyCache fun c => { c with prop := c.prop.insert p w }
    return w

/-- Translates a proposition into a wire, running `formulaAux` with a large fuel bound. -/
def formula (p : Expr) : Asm Wire :=
  formulaAux 1000000000 p
end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
