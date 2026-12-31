/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Chords

/-!
# Silk prover: reading terms
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean Meta

/-- Head beta, zeta, or unfold a reducible definition. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .mdata _ f => return some (mkAppN f e.getAppArgs)
  | .lam .. =>
    return if e.isApp then some e.headBeta else none
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .fvar id =>
    (← id.getDecl).value?.mapM fun f => return mkAppN (← instantiateMVars f) e.getAppArgs
  | .const n _ =>
    if ← isReducible n then unfoldDefinition? e
    else return none
  | _ => return none

/-- Tests whether two expressions are equal, first syntactically and then up to definitional
equality. -/
@[inline] def equalTypes (t u : Expr) : MetaM Bool :=
  if t == u then pure true else isDefEq t u

/-- Tests whether the type `t` is definitionally `Nat`. -/
def isNat (t : Expr) : MetaM Bool := equalTypes t (mkConst ``Nat)
/-- Tests whether the type `t` is definitionally the prover's span type. -/
def isSpan (t : Expr) : Asm Bool := do equalTypes t (← read).span
/-- Tests whether the type `t` is definitionally the prover's field `F`. -/
def isField (t : Expr) : Asm Bool := do equalTypes t (← read).F

/-- Deduplicate opaque terms by defeq against other terms with same head. -/
def reuse (e : Expr) : Asm Expr := do
  let f := match e.getAppFn with
    | .const n _ => mkConst n
    | f => f
  let ts := (← get).cache.opaqueTerms.getD f []
  for t in ts do
    if ← equalTypes e t then return t
  modifyCache fun c => { c with opaqueTerms := c.opaqueTerms.insert f (e::ts) }
  return e

/-- Bounded recursion implementing `readNat`; the first argument limits the depth. -/
def readNatAux (recursionLimit : Nat) (e : Expr) : Asm Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let add x y := mkApp2 (mkConst ``Nat.add) x y
    if e.rawNatLit?.isSome then return e
    if let some y := (← get).cache.nat[e]? then return y
    let y ← Core.withIncRecDepth do
      match_expr e with
      | Nat.zero => return mkRawNatLit 0
      | Nat.succ n => return add (← readNatAux bound n) (mkRawNatLit 1)
      | OfNat.ofNat _ n _ => readNatAux bound n
      | HAdd.hAdd a b _ _ x y =>
        if (← isNat a) && (← isNat b) then return add (← readNatAux bound x) (← readNatAux bound y)
        else reuse e
      | Nat.add x y => return add (← readNatAux bound x) (← readNatAux bound y)
      | _ => if let some t ← step? e then readNatAux bound t else reuse e
    modifyCache fun c => { c with nat := c.nat.insert e y }
    return y

/-- Parses a natural number expression into the form used by the prover. -/
def readNat (e : Expr) : Asm Expr :=
  readNatAux 1000000000 e

/-- Bounded recursion implementing `readEl`; the first argument limits the depth. -/
def readElAux (recursionLimit : Nat) (e : Expr) : Asm El :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let other (e : Expr) : Asm El := do el (← reuse e)
    if let some x := (← get).cache.elem[e]? then return x
    let x ← Core.withIncRecDepth do
      match_expr e with
      | OfNat.ofNat _ n _ =>
        match n.rawNatLit? with
        | some 0 => eZero
        | some 1 => eOne
        | some _ => eNat n
        | none => other e
      | Zero.zero _ _ => eZero
      | One.one _ _ => eOne
      | Nat.cast _ _ n => eNat (← readNat n)
      | Int.cast _ _ n => eInt (← reuse n)
      | Neg.neg _ _ x => eNeg (← readElAux bound x)
      | Inv.inv _ _ x => eInv (← readElAux bound x)
      | HAdd.hAdd a b _ _ x y =>
        if (← isField a) && (← isField b) then eAdd (← readElAux bound x) (← readElAux bound y)
        else other e
      | Add.add _ _ x y => eAdd (← readElAux bound x) (← readElAux bound y)
      | HSub.hSub a b _ _ x y =>
        if (← isField a) && (← isField b) then eSub (← readElAux bound x) (← readElAux bound y)
        else other e
      | Sub.sub _ _ x y => eSub (← readElAux bound x) (← readElAux bound y)
      | HMul.hMul a b _ _ x y =>
        if (← isField a) && (← isField b) then eMul (← readElAux bound x) (← readElAux bound y)
        else other e
      | Mul.mul _ _ x y => eMul (← readElAux bound x) (← readElAux bound y)
      | HDiv.hDiv a b _ _ x y =>
        if (← isField a) && (← isField b) then eDiv (← readElAux bound x) (← readElAux bound y)
        else other e
      | Div.div _ _ x y => eDiv (← readElAux bound x) (← readElAux bound y)
      | HPow.hPow a b _ _ x n =>
        if (← isField a) && (← isNat b) then ePow (← readElAux bound x) (← readNat n)
        else other e
      | _ => if let some t ← step? e then readElAux bound t else other e
    modifyCache fun c => { c with elem := c.elem.insert e x }
    return x

/-- Parses a field element expression into a prover element. -/
def readEl (e : Expr) : Asm El :=
  readElAux 1000000000 e

/-- Bounded recursion implementing `readSpan`; the first argument limits the depth. -/
def readSpanAux (recursionLimit : Nat) (e : Expr) : Asm Node :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let other (e : Expr) : Asm Node := do node (← reuse e)
    if let some x := (← get).cache.nodes[e]? then return x
    let x ← Core.withIncRecDepth do
      match_expr e with
      | OfNat.ofNat _ n _ =>
        match n.rawNatLit? with
        | some 0 => s0
        | some 1 => s1
        | _ => other e
      | Zero.zero _ _ => s0
      | One.one _ _ => s1
      | Bot.bot _ _ => s0
      | Top.top _ _ => sTop
      | Max.max _ _ a b => sAdd (← readSpanAux bound a) (← readSpanAux bound b)
      | Min.min _ _ a b => sInf (← readSpanAux bound a) (← readSpanAux bound b)
      | HAdd.hAdd a b _ _ x y =>
        if (← isSpan a) && (← isSpan b) then sAdd (← readSpanAux bound x) (← readSpanAux bound y)
        else other e
      | Add.add _ _ x y => sAdd (← readSpanAux bound x) (← readSpanAux bound y)
      | HMul.hMul a b _ _ x y =>
        if (← isSpan a) && (← isSpan b) then sMul (← readSpanAux bound x) (← readSpanAux bound y)
        else other e
      | Mul.mul _ _ x y => sMul (← readSpanAux bound x) (← readSpanAux bound y)
      | HDiv.hDiv a b _ _ x y =>
        if (← isSpan a) && (← isSpan b) then sDiv (← readSpanAux bound x) (← readSpanAux bound y)
        else other e
      | Div.div _ _ x y => sDiv (← readSpanAux bound x) (← readSpanAux bound y)
      | HPow.hPow a b _ _ x n =>
        if (← isSpan a) && (← isNat b) then sPow (← readSpanAux bound x) (← readNat n)
        else other e
      | Silk.atom _ _ x => return (← readEl x).atom
      | subfield _ _ k => sField (← reuse k)
      | _ => if let some t ← step? e then readSpanAux bound t else other e
    modifyCache fun c => { c with nodes := c.nodes.insert e x }
    return x

/-- Parses a span expression into a graph node. -/
def readSpan (e : Expr) : Asm Node :=
  readSpanAux 1000000000 e

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
