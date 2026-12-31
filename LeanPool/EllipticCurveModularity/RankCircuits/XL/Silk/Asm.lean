/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Replay

/-!
# Silk prover: clause assembly
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean Meta

/-- An expression registered in the prover, together with its index. -/
structure Node where
  /-- The index of the node. -/
  i : Nat
  /-- The Lean expression of the node. -/
  val : Expr
deriving Inhabited

/-- A field element as an expression, together with the node of its atom. -/
structure El where
  /-- The expression for the element. -/
  val : Expr
  /-- The node associated with the element. -/
  atom : Node
deriving Inhabited

/-- SAT literal connected to an object-language proposition.
`give`: transport a proof of the literal into the proposition;
`kill`: use a proof of the opposite literal and a proof of the proposition.
Callbacks preserve bvar scope (ambient expressions closed). -/
structure Wire where
  /-- The SAT literal of the wire. -/
  lit : Lit
  /-- The proposition represented by the wire. -/
  type : Expr
  /-- Turns a proof of the literal into a proof of the proposition. -/
  give : Expr → Expr
  /-- Combines a proof of the negated literal with a proof of the proposition into a contradiction.
  -/
  kill : Expr → Expr → Expr
deriving Inhabited

/-- Changes the proposition of a wire, using the given proof translations in both directions. -/
def Wire.cast (w : Wire) (type : Expr) (out back : Expr → Expr) : Wire where
  lit := w.lit
  type
  give p := out (w.give p)
  kill p q := w.kill p (back q)

/-- Changes the proposition of a wire along a proof of an `Iff`. -/
def Wire.convert (w : Wire) (type iffPr : Expr) : Wire :=
  w.cast type
    (mkApp <| mkApp3 (mkConst ``Iff.mp) w.type type iffPr)
    (mkApp <| mkApp3 (mkConst ``Iff.mpr) w.type type iffPr)

/-- The wire for the negation of a wire's proposition. -/
def Wire.neg (w : Wire) : Wire where
  lit := w.lit.neg
  type := mkNot w.type
  give p := mkLambda `h .default w.type <| w.kill (p.liftLooseBVars 0 1) (.bvar 0)
  kill p n := mkApp n (w.give p)

/-- The arithmetic form of an element: a sum, difference, product or power. -/
inductive Form where
  | add (x y : El)
  | sub (x y : El)
  | mul (x y : El)
  | pow (x : El) (n : Expr)

/-- Extra rule triggers after parsing. -/
structure Queue where
  /-- Queued prime ideal hypotheses, as pairs of nodes with their wire. -/
  roots : Array (Node × Node × Wire) := #[] -- prime ideals
  /-- Queued local ring hypotheses, as pairs of nodes with their wire. -/
  locals : Array (Node × Node × Wire) := #[]
  /-- Queued subfield-type hypotheses, as a node with its wire. -/
  safes : Array (Node × Wire) := #[]
  /-- Recorded pairs of an element and its inverse. -/
  inverses : Array (El × El) := #[]
  /-- Recorded powers, as base node, exponent and result node. -/
  powers : Array (Node × Expr × Node) := #[]
  /-- Recorded elements together with their arithmetic forms. -/
  forms : Array (El × Form) := #[]
  /-- The node of the top span, if it has been created. -/
  top : Option Node := none

/-- Memo tables of the prover for numerals, nodes, elements, propositions and opaque terms. -/
structure Cache where
  /-- Cached results of reading natural number expressions. -/
  nat : Std.HashMap Expr Expr := {}
  /-- Cached nodes for expressions. -/
  nodes : Std.HashMap Expr Node := {}
  /-- Cached elements for expressions. -/
  elem : Std.HashMap Expr El := {}
  /-- Cached wires for propositions. -/
  prop : Std.HashMap Expr Wire := {}
  /-- Lists of opaque term expressions, indexed by expression. -/
  opaqueTerms : Std.HashMap Expr (List Expr) := {}

/-- The node table of the prover with its saturation rules and queued work. -/
structure Layout where
  /-- The registered node expressions in index order. -/
  nodes : Array Expr := #[]
  /-- The index of each registered expression. -/
  index : Std.HashMap Expr Nat := {}
  /-- The collected saturation rules. -/
  rules : Rules := {}
  /-- The queued items awaiting processing. -/
  queue : Queue := {}

/-- The propositional part of the prover: variables, their index and the clauses. -/
structure Clauses where
  /-- The SAT variables in index order. -/
  vars : Array Var := #[]
  /-- The index of each SAT variable. -/
  index : Std.HashMap Var Nat := {}
  /-- The emitted clauses. -/
  clauses : Array Clause := #[]

/-- The state of clause assembly: node layout, SAT clauses and caches. -/
structure State where
  /-- The node layout. -/
  layout : Layout := {}
  /-- The SAT variables and clauses. -/
  sat : Clauses := {}
  /-- The memo tables. -/
  cache : Cache := {}

/-- The clause assembly monad: a `Fiber` environment and `State` over `MetaM`. -/
abbrev Asm := ReaderT Fiber (StateRefT State MetaM)

/-- The solver `Problem` assembled from the final state and the fiber. -/
def State.problem (s : State) (f : Fiber) : Problem where
  toFiber := f
  nodes := s.layout.nodes
  g := .make s.layout.nodes.size
  rules := s.layout.rules
  vars := s.sat.vars
  clauses := s.sat.clauses

/-- Applies the constant `name`, specialized to the current fiber, to the arguments. -/
def app (name : Name) (args : Array Expr) : Asm Expr :=
  return mkAppN ((← read).atF name) args

/-- Updates the node layout in the state. -/
@[inline] def modifyLayout (f : Layout → Layout) : Asm Unit :=
  modify fun s => { s with layout := f s.layout }

/-- Updates the work queue in the state. -/
@[inline] def modifyQueue (f : Queue → Queue) : Asm Unit :=
  modifyLayout fun s => { s with queue := f s.queue }

/-- Updates the SAT part of the state. -/
@[inline] def modifySat (f : Clauses → Clauses) : Asm Unit :=
  modify fun s => { s with sat := f s.sat }

/-- Updates the saturation rules in the state. -/
@[inline] def modifyRules (f : Rules → Rules) : Asm Unit :=
  modifyLayout fun s => { s with rules := f s.rules }

/-- Updates the memo tables in the state. -/
@[inline] def modifyCache (f : Cache → Cache) : Asm Unit :=
  modify fun s => { s with cache := f s.cache }

/-- Returns the node of an expression and whether it is new, failing beyond 512 nodes. -/
def intern (e : Expr) : Asm (Node × Bool) := do
  if let some i := (← get).layout.index[e]? then return (⟨i,e⟩, false)
  let i := (← get).layout.nodes.size
  if i >= 512 then throwError "silk: node limit (try silk only [...])"
  modifyLayout fun s => { s with index := s.index.insert e i, nodes := s.nodes.push e }
  return (⟨i,e⟩,true)

/-- Returns the node of an expression, running `init` when it is first created. -/
def node (e : Expr) (init : Node → Asm Unit := fun _ => pure ()) : Asm Node := do
  let (a,new) ← intern e
  if new then init a
  return a

/-- Returns the wire of a SAT variable and whether the variable is new. -/
def wire (v : Var) (type : Expr) : Asm (Wire × Bool) := do
  if let some i := (← get).sat.index[v]? then return (mk i,false)
  let i := (← get).sat.vars.size
  modifySat fun s => { s with index := s.index.insert v i, vars := s.vars.push v }
  return (mk i,true)
where
  mk i : Wire := ⟨⟨i,true⟩,type,id,mkApp⟩

/-- Returns the wire of a proposition, running `init` when it is first created. -/
def prop (type : Expr) (init : Wire → Asm Unit := fun _ => pure ()) : Asm Wire := do
  let (w,new) ← wire (.prop type) type
  if new then init w
  return w

/-- The wire for the ternary relation `M` on three nodes. -/
def triple (a b c : Node) : Asm Wire := do
  let P ← app ``M #[a.val,b.val,c.val]
  return (← wire (.triple ⟨a.i,b.i,c.i⟩) P).1

/-- Adds a clause with the given literals and proof constructor. -/
def emit (body : Array Lit) (make : Array Expr → Expr) : Asm Unit :=
  modifySat fun s => { s with clauses := s.clauses.push { body, make } }

/-- Adds the clause saying that the wires `using_` imply `out`, justified by `pf`. -/
def infer (using_ : Array Wire) (out : Wire) (pf : Expr) : Asm Unit :=
  let body := (using_.map Wire.lit).push out.lit.neg
  emit body fun ps => out.kill ps.back! <|
    mkAppN pf (using_.zipWith Wire.give ps.pop)

/-- Adds a clause saying the wires `using_` are jointly contradictory, justified by `pf`. -/
def refute (using_ : Array Wire) (pf : Expr) : Asm Unit :=
  emit (using_.map Wire.lit) fun ps => mkAppN pf (using_.zipWith Wire.give ps)

/-- Adds a unit clause making the wire true, justified by the proof `pf`. -/
def assert (w : Wire) (pf : Expr) : Asm Unit :=
  emit #[w.lit.neg] fun ps => w.kill ps[0]! pf

/-- Adds the clause deriving `dest` from the structure projection number `idx` of `src`. -/
def project (src dest : Wire) (idx : Nat) (typeName : Name) : Asm Unit :=
  emit #[src.lit, dest.lit.neg] fun ps =>
    dest.kill ps[1]! (mkProj typeName idx (src.give ps[0]!))

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
