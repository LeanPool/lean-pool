/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public meta import Lean.ProjFns
public meta import Lean.Meta.WHNF
public meta import Lean.Meta.Tactic.Delta

/-!
Heuristic atom bucketing by a syntactic signature up to shallow depth.
We then use defeq at instances transparency within a bucket. Like
`Lean.Meta.canon`, but try to account also for beta- and abbrev-reduction.
This matters e.g. for coercions, functions under sums, and trigger patterns.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic.Canon
open Lean Meta

/-- Canonicalization caches: normal forms, signatures and buckets of representative terms. -/
structure State where
  /-- Cache of normalized expressions. -/
  normCache : Std.HashMap Expr Expr := {}
  /-- Cache of expression signatures by depth. -/
  sigCache : Std.HashMap (Nat × Expr) UInt64 := {}
  /-- Representative terms grouped by proposition flag and signature. -/
  buckets : Std.HashMap (Bool × UInt64) (List Expr) := {}

/-- The canonicalization monad over `MetaM`. -/
abbrev M := StateRefT State MetaM

private def step? (e : Expr) (zeta : Bool) (norm : Expr → M Expr) : M (Option Expr) := do
  let project (x : Expr) : M (Option Expr) := do
    let .proj _ i major := x.getAppFn | return none
    let some f ← projectCore? (← norm major) i | return none
    return some (mkAppN f x.getAppArgs)
  let rep f := some (mkAppN f e.getAppArgs)
  match e.getAppFn with
  | .mdata _ f => return rep f
  | .letE _ _ v b _ => return rep (b.instantiate1 v)
  | .lam .. => return if e.isApp then some e.headBeta else none
  | .fvar id =>
    if zeta then
      if let some v := (← id.getDecl).value? then return rep (← instantiateMVars v)
    return none
  | .const n _ =>
    if let some info ← getProjectionFnInfo? n then
      -- Avoid traversing instances.
      if info.fromClass then return none
      if let some x ← delta? e then project x else return none
    else if ← isReducible n then delta? e
    else return none
  | .proj .. => project e
  | _ => return none

/-- Bounded recursion implementing `norm`; the first argument limits the depth. -/
private def normAux (recursionLimit : Nat) (zeta : Bool) (e : Expr) : M Expr :=
  match recursionLimit with
  | 0 => throwError "trop: norm recursion limit exhausted"
  | bound + 1 => do
    if let some t := (← get).normCache[e]? then return t
    let t ← withIncRecDepth do
      Lean.Core.checkSystem "trop signature"
      if let some u ← step? e zeta (normAux bound zeta) then normAux bound zeta u else pure e
    modify fun s => { s with normCache := s.normCache.insert e t }
    return t

private def norm (zeta : Bool) (e : Expr) : M Expr :=
  normAux 1000000000 zeta e
/-- Bounded recursion implementing `sig`; the first argument limits the depth. -/
private def sigAux (recursionLimit : Nat) (zeta : Bool) (e : Expr) (depth : Nat) : M UInt64 :=
  match recursionLimit with
  | 0 => throwError "trop: sig recursion limit exhausted"
  | bound + 1 => do
    if depth == 0 then return 0
    let key := (depth, e)
    if let some h := (← get).sigCache[key]? then return h
    let inspect (hash : UInt64) (ty : Expr) : M UInt64 := do
      if depth ≤ 1 then return hash
      let mut t := ty
      let mut h := hash
      for arg in e.getAppArgs do
        let .forallE _ _ body bi := t.consumeMData | break
        if bi.isExplicit && !(← isProof arg) then
          h := mixHash h (← sigAux bound zeta arg (depth-1))
        t := body
      return h
    let h ← withIncRecDepth do
      Lean.Core.checkSystem "trop signature"
      let t ← norm zeta e
      if e != t then sigAux bound zeta t depth
      else
        match e.getAppFn with
        | .const n _ => inspect (hash n) (← getConstInfo n).type
        | .fvar id => inspect (hash id) (← id.getDecl).type
        | .lit .. => pure (hash e)
        | _ => pure 0
    modify fun s => { s with sigCache := s.sigCache.insert key h }
    return h

private def sig (zeta : Bool) (e : Expr) (depth : Nat) : M UInt64 :=
  sigAux 1000000000 zeta e depth
/-- Returns an existing representative defeq to `e` in its signature bucket, or records `e` as a new
one. -/
def canon (zeta isProp : Bool) (depth : Nat) (e : Expr) : M Expr := do
  let h := (isProp, ← sig zeta e depth)
  let bucket := (← get).buckets.getD h []
  for t in bucket do
    if ← withTransparency .instances (isDefEq e t) then return t
  modify fun s => { s with buckets := s.buckets.insert h (e :: bucket) }
  return e

end OAI.NumberTheory.RankCircuits.Tropic.Canon
