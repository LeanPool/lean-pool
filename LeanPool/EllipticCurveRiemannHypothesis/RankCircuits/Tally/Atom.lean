/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Normal

/-!
# Pushing sums inward
-/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

universe u v

theorem argEq {K : Type u} {ι : Sort v} (S : (ι → K) → K) (f g : ι → K)
    (h : ∀ i, f i = g i) : S f = S g :=
  congrArg S (funext h)

meta section
open Lean Meta

/-- Certifies an expression as a constant under the sum: zero, probability, mass, or a general
constant value. -/
def asConst (t : Op) (e : Expr) : M Cert := do
  if ← isZero t.s e then return t.zero
  if ← t.useProb then return ← t.prob e
  if ← isOne t.s e then return t.massCert
  return t.constantValue e

/-- Certifies an expression as an atom of the sum by abstracting it over the sum index. -/
def asAtom (t : Op) (e : Expr) : M Cert := do
  t.selfCert ((← head e).abstract #[mkFVar (← index)])

/-- Applies a scaling operation (negation, left or right multiplication, division) to a certificate.
-/
def asScale (t : Op) (op : Scale) (a : Cert) : Cert :=
  match op with
  | .neg => t.neg a
  | .left c => t.mulLeft c a
  | .right c => t.mulRight c a
  | .div c => t.div c a

/-- Bounded recursion implementing `linear`; the first argument limits the depth. -/
def linearAux (recursionLimit : Nat) (t : Op) (e : Expr) : M (Option Cert) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    memo State.linear (fun st v => { st with linear := v }) e do
      let child (x : Expr) : M Cert := do
        if let some a ← linearAux bound t x then return a
        asAtom t x
      let e ← head e
      match ← form e with
      | .const => return some (← asConst t e)
      | .scalar op x => return some (asScale t op (← child x))
      | .plus sub x y => return some (t.plus sub (← child x) (← child y))
      | _ => return none

/-- Linear evaluation, under an index binder (`index`). The operator is
fixed for this binder and came from outside it; result likewise lives in
the context outside that binder (in particular, extracting only constants
and scalars that don't depend on index).

Returns none at an atom, since we don't need its validity unless really
using it in a linear combination.
-/
def linear (t : Op) (e : Expr) : M (Option Cert) :=
  linearAux 1000000000 t e
/-- Congruence followed by linear evaluation, under fresh index `x`.
Result outside `x`. `a` rewrites `f x`. -/
def finishAtomizeSum (t : Op) (f x : Expr) (a : Rewrite) : M Rewrite := do
  let g := fn t.i (a.stop.abstract #[x])
  let w : Rewrite := {
    start := mkApp t.op f
    stop := mkApp t.op g
    pf? := a.pf?.map fun h =>
      mkAppN (mkConst ``argEq [t.s.u,t.v])
        #[t.s.K,t.i,t.op,f,g,fn t.i (h.abstract #[x])]
  }
  match ← linear t a.stop with
  | none => return w
  | some c => return t.s.trans w (t.eq c)

/-- Rewrites a sum of `f` by atomizing its summand, visiting nested sums and normalizing when
configured. -/
def atomizeSum (visit : Expr → M Rewrite) (t : Op) (f : Expr) : M Rewrite :=
  scopedVar t.i fun x => do
    let e ← head (mkApp f x)
    let a ← if (← cfg).nested then visit e else pure (.rfl e)
    let a ←
      if (← cfg).expand then pure <| t.s.trans a (← normalize a.stop)
      else pure a
    finishAtomizeSum t f x a

/-- Lifts a rewrite through a power `g _ y` with fixed exponent `y`. -/
def viaPow (s : Scalars) (g y : Expr) (a : Rewrite) : Rewrite :=
  -- `g` has type like `K → ℕ → K`.
  let w := s.unary (fn s.K (mkApp2 g (.bvar 0) y)) a
  { w with start := mkApp2 g a.start y, stop := mkApp2 g a.stop y }

/-- Tests whether `g` is a power function with natural or integer exponent over the scalar field. -/
def exponent? (s : Scalars) (g : Expr) : MetaM Bool := do
  unless g.isAppOf ``HPow.hPow || g.isAppOf ``Pow.pow do return false
  let test n := hasType g (arr s.K (arr (mkConst n) s.K))
  if ← test ``Nat then return true
  test ``Int

/-- Bounded recursion implementing `atomize`; the first argument limits the depth. -/
def atomizeAux (recursionLimit : Nat) (e : Expr) : M Rewrite :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    memo State.atom (fun st v => { st with atom := v }) e do
      let s ← scalars
      let e ← head e
      let .app f y := e | return .rfl e
      if ← hasType f (arr s.K s.K) then
        if let .app g x := f then
          if ← hasType g (arr s.K (arr s.K s.K)) then
            return s.binary g (← atomizeAux bound x) (← atomizeAux bound y)
        return s.unary f (← atomizeAux bound y)
      if let some t ← loadOp? f then return ← atomizeSum (atomizeAux bound) t y
      if let .app g x := f then
        if ← exponent? s g then return viaPow s g y (← atomizeAux bound x)
      return .rfl e

/-- Atomizes an expression using a very large recursion fuel. -/
def atomize (e : Expr) : M Rewrite :=
  atomizeAux 1000000000 e
/-- Core of `atom_sum` on a relation. -/
def atomRelation (R x y : Expr) : M Rewrite := do
  let s ← scalars
  return s.map₂ (mkSort 0) (.succ .zero) R (← atomize x) (← atomize y)

end
end OAI.NumberTheory.RankCircuits.Tally.Engine
