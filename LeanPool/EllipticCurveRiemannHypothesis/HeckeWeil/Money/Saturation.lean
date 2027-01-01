/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Money.Parse

/-!
# Data structures for theory instantiation

First take a small closure of the input terms, in particular introducing
`y * log x` for variable exponents. We also assign a log node (possibly already present)
to some terms, the "ports". Proof search is via an LP combining linear facts
with facts linear in the logs of these ports.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money

theorem absurdLe (a b : ℝ) : a ≤ b → b < a → False := fun h => not_lt.mpr h
theorem absurdLt (a b : ℝ) : a < b → b ≤ a → False := fun h => not_le.mpr h

meta section
open Lean

/-- One of the terms where we'll use both value (`x`) and log (`l`). -/
structure Port where
  /-- The term index of the value `x` of the port. -/
  x : Nat
  /-- The term index of the logarithm `l` of the port. -/
  l : Nat
  deriving Inhabited

/-- The variable `x` as a linear term, with index `0` giving zero. -/
def Lin.ofId (x : Nat) : Lin := if x == 0 then .zero else .var x

/-- Contrapose an implication (must involve inequalities only), moving premise
`idx` to conclusion, negating the old conclusion and putting it first.
Not for learned rules (`lemma?` must be `none`). -/
def Rule.contra (v : Search.Env) (r : Rule) (idx : Nat) : Rule :=
  let u := r.deps[idx]!
  let deps := #[r.out.opposite] ++ r.deps.eraseIdx! idx
  { r with
    out := u.opposite
    deps
    pf := fun hs => Id.run do
      -- Build closed contrapositive proof, then apply (to avoid putting
      -- references to earlier steps under a lambda).
      let k := deps.size
      let other := Array.ofFn (n := k - 1) fun i => Expr.bvar (k - 1 - i.val)
      let p := r.pf (other.insertIdx! idx (.bvar 0))
      let n := if r.out.rel == .le then ``absurdLe else ``absurdLt
      let bad := mkApp4 (mkConst n) (r.out.l.expr v) (r.out.r.expr v) p (.bvar k)
      let root := mkApp3 (mkConst (if u.rel == .le then ``refuteLe else ``refuteLt))
        (u.l.expr v) (u.r.expr v) (mkLambda `p .default (u.expr v) bad)
      let tys := deps.map (Fact.expr v)
      let ty := tys.foldr (mkForall `p .default) (u.opposite.expr v)
      let f := mkApp2 (mkConst ``protectCut) ty (tys.foldr (mkLambda `p .default) root)
      return mkAppN f hs
  }

namespace Closure

/-- Saturation state: the problem, the live terms and reductions for variable powers. -/
structure State extends Problem where
  /-- Whether logarithm reasoning is enabled. -/
  logs : Bool
  /-- IDs of the active terms (closed under subterms, in a topological order).
  Can be a small subset of the arena: pruning and derived terms
  that don't survive normalization. -/
  live : Array Nat := #[]
  /-- A natural number counter `seen` of the saturation state, initially `0`. -/
  seen : Nat := 0
  /-- Reductions of `y * log x` at live `rpow` terms with `y` nonliteral,
  if `logs`. -/
  powers : Std.HashMap Nat Reduction := {}
  /-- Extra rules (extensions can contribute). -/
  extra : Array Rule := #[]
  deriving Inhabited

/-- State monad for saturation. -/
abbrev M := StateM State

/-- Runs an arena-building action inside the saturation monad. -/
@[inline] def build {α} (b : Build α) : M α :=
  modifyGet fun s =>
    let (r, a) := b s.arena
    (r, { s with arena := a })

/-- Bounded recursion implementing `need`; the first argument limits the depth. -/
def needAux (recursionLimit : Nat) (i : Nat) : M Unit :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if (← get).seen.testBit i then return
    let op := (← get).arena.op i
    modify fun s => { s with seen := s.seen ||| (1 <<< i) }
    for x in op.args do needAux bound x
    modify fun s => { s with live := s.live.push i }
    if (← get).logs then
      if let .rpow x y := op then
        if ((← get).arena.rat? y).isNone then
          let r ← build (do Build.mul (← Build.term y) (← Build.mk (.log x)))
          (needAux bound) r.id
          modify fun s => { s with powers := s.powers.insert i r }

/-- Activate a term, closing under subterms and generated powers auxiliary terms.
For termination, `rpow` depth doesn't increase on subterms, and
strictly decreases on the generated term. -/
def need (i : Nat) : M Unit :=
  needAux 1000000000 i
/-- The initial saturation state containing zero, one and the terms of the inputs. -/
def start (p : Problem) (logs : Bool) : State :=
  let go : M Unit := do
    need 0
    need 1
    for r in (← get).inputs do
      need r.x
      need r.y
  (go.run { toProblem := p, logs }).2

end Closure

/-- Closure state with port logs assigned (the logs needn't be live terms). -/
structure World extends Closure.State where
  /-- The ports, that is, terms for which both value and logarithm are used. -/
  ports : Array Port := #[]
  /-- x ↦ l -/
  links : Std.HashMap Nat Nat := {}
  /-- index of log 2, used for dyadic comparisons if logs -/
  L : Nat := 0
  deriving Inhabited

/-- The logarithm node linked to `x`, if any. -/
@[inline] def World.l? (w : World) (x : Nat) := w.links[x]?
/-- The logarithm node linked to `x`. -/
@[inline] def World.l (w : World) (x : Nat) := w.links[x]!

namespace Closure
/-- State monad over the saturated world. -/
abbrev W := StateM World

/-- Makes `x` a port by creating and linking its logarithm node. -/
def mark (x : Nat) : W Unit := modify fun w =>
  if (w.l? x).isSome then w
  else
    let (t, a) := Build.mk (.log x) w.arena
    { w with arena := a, ports := w.ports.push ⟨x, t.id⟩, links := w.links.insert x t.id }

/-- Bounded recursion implementing `literal`; the first argument limits the depth. -/
def literalAux (recursionLimit : Nat) (x : Nat) : W Unit :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    match (← get).arena.op x with
    | .const .. => mark x
    | .neg y => literalAux bound y
    | _ => pure ()

/-- Processes `x` as a literal constant within a fixed fuel bound. -/
def literal (x : Nat) : W Unit :=
  literalAux 1000000000 x
/-- Completes saturation into a `World`, adding ports and logarithm nodes when logs are enabled. -/
def finish (s : State) : World := Id.run do
  if !s.logs then return { toState := s }
  let (two, s) := (build (Build.rat 2)).run s
  -- L is not necessarily a port log (if 2 does not occur).
  let (log2, s) := (build (Build.mk (.log two.id))).run s
  let action : W Unit := do
    mark 1
    for i in (← get).live do
      match (← get).arena.op i with
      | .mul x y => mark i; mark x; mark y
      | .inv x | .sqrt x | .pow x _ | .rpow x _ => mark i; mark x
      | .exp x => mark i; mark x
      | .log x => mark x; mark i
      | .add x y | .max x y => literal x; literal y
      | _ => pure ()
    for h in (← get).inputs do
      literal h.x
      literal h.y
    -- For negative and absolute value ports, also mark the argument.
    for i in (← get).live.reverse do
      if ((← get).l? i).isSome then
        match (← get).arena.op i with
        | .neg x | .abs x => mark x
        | _ => pure ()
  return (action.run { toState := s, L := log2.id }).2

end Closure

/-- Static rule database. Picker queues contain those rules to be tried as splitters
by scanning for violations. They're intended to cover (logically) all the rules
modulo linear arithmetic and unconditional facts. -/
structure DB where
  /-- The static rules of the database. -/
  rules : Array Rule := #[]
  /-- The array of rules classed as `urgent`. -/
  urgent : Array Rule := #[]
  /-- The array of rules held under `picker` in the database. -/
  picker : Array Rule := #[]
  /-- Potential value-space constraints for guiding bridge comparisons. -/
  rows : Array Fact := #[]
  deriving Inhabited

namespace DB
/-- Monad for emitting rules: reads the world and updates the database. -/
abbrev M := ReaderT World (StateM DB)

/-- Rule head, usually proof lemma applied to some arguments. -/
def head (name : Name) (xs : Array Expr) := mkAppN (mkConst name) xs

/-- Adds a rule to the database, optionally as an LP row and to a picking queue. -/
def post (r : Rule) (row := false) (pick := true) (urgent := false) : M Unit :=
  modify fun d =>
    let d := { d with rules := d.rules.push r }
    let d := if row then { d with rows := d.rows.push r.out } else d
    if !pick || r.skipLP || r.deps.isEmpty then d
    else if urgent then { d with urgent := d.urgent.push r }
    else { d with picker := d.picker.push r }

/-- Posts an unconditional fact. -/
def tell (pf : Expr) (out : Fact) (row := false) : M Unit :=
  post (.unit out pf) row

/-- Posts an unconditional fact as an LP row. -/
def base (pf : Expr) (out : Fact) : M Unit := tell pf out true

/-- Posts a conditional rule deriving `out` from the facts `deps`. -/
def imp (pf : Expr) (deps : Array Fact) (out : Fact) (row := false) : M Unit :=
  post { out, deps, pf := mkAppN pf } row

/-- LP-redundant implication. Only if conclusion follows *linearly*
from premises and unit facts. (Avoid cycles of skipped facts.) -/
def red (pf : Expr) (deps : Array Fact) (out : Fact) : M Unit :=
  post { out, deps, pf := mkAppN pf, skipLP := true }

/-- Also add contrapositives. For clauses on inequalities only. Can
designate a contrapositive as preferred direction for searching. -/
def clause (pf : Expr) (deps : Array Fact) (out : Fact)
    (redundant := false) (prefer : Option Nat := none) (urgent := false) : M Unit := do
  let r : Rule := { out, deps, pf := mkAppN pf, skipLP := redundant }
  post r (pick := prefer.isNone) (urgent := urgent)
  for i in [:deps.size] do
    post (r.contra (← read).arena.v i) (pick := prefer == some i) (urgent := urgent)

end DB
end
end OAI.NumberTheory.HeckeWeil.Money
