/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Kronecker

/-!
# Kron tactic
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Kron.Meta
open Lean Meta

/-- The unary operations of the tape language: negation and raising to a natural power. -/
inductive Unary
| neg
| pow (n : Nat)

/-- The binary ring operations of the tape language: addition, subtraction and multiplication. -/
inductive Binary
| add | sub | mul

/-- A leaf of an arithmetic expression: either an indexed atom or a numeral. -/
inductive Leaf
| atom (i : Nat)
| num (n : Nat)

/-- An instruction of the expression tape: a leaf, a unary or binary operation on earlier nodes, or
a radical adjunction. -/
inductive Instr
| base (k : Leaf)
| unary (k : Unary) (x : Nat)
| binary (k : Binary) (x y : Nat)
| rad (d c : Nat) (h : Expr)

/-- A straight-line program of expression nodes, with the node indices of the two sides of an
equation. -/
structure Tape where
  /-- The expressions paired with the instructions computing them, in evaluation order. -/
  nodes : Array (Expr × Instr)
  /-- The node index of the left-hand side. -/
  lhs : Nat
  /-- The node index of the right-hand side. -/
  rhs : Nat

-- A staged interpreter. On adjoining each radical the effects
-- of previous computations can be lifted to the new environment.
/-- An interpreter for tapes: a starting environment and handlers for leaves, operations and radical
adjunctions. -/
structure Player (ε α : Type) (m : Type → Type) where
  /-- The initial environment. -/
  start : ε
  /-- The handler producing the value of a leaf. -/
  base : Expr → Leaf → m α
  /-- The handler applying a unary operation in a given environment. -/
  unary : ε → Expr → Unary → α → m α
  /-- The handler applying a binary operation in a given environment. -/
  binary : ε → Expr → Binary → α → α → m α
  /-- The handler for a radical adjunction, returning a new environment, the radical's value and a
  lift of old values. -/
  rad : ε → Expr → α → α → Expr → (ε × α × (α → α))

variable {m : Type → Type} {ε α : Type}

/-- A stack of environments, each with the map lifting values into it. -/
structure Frames (ε α : Type) where
  /-- The environments paired with their value-lifting maps, indexed by stage. -/
  stage : Array (ε × (α → α))

variable [Inhabited α] [Inhabited ε]

/-- Lifts a value tagged with its stage through the successive stage maps up to stage `j`. -/
def together (F : Frames ε α) (x : Nat × α) (j : Nat) : α := Id.run do
  let mut a := x.2
  for i in [x.1:j] do a := F.stage[i+1]!.2 a
  return a

/-- Runs a `Player` over a tape, returning the final environment and the values of the two sides. -/
def Player.play [Monad m] (P : Player ε α m) (t : Tape) : m (ε × α × α) := do
  let mut F : Frames ε α := ⟨#[(P.start,id)]⟩
  let mut s : Array (Nat × α) := #[]
  for (e,cmd) in t.nodes do
    match cmd with
    | .base k => s := s.push (0, ← P.base e k)
    | .unary k i =>
      let (r,x) := s[i]!
      s := s.push (r, ← P.unary F.stage[r]!.1 e k x)
    | .binary k i j =>
      let x := s[i]!
      let y := s[j]!
      let r := max x.1 y.1
      s := s.push (r, ← P.binary F.stage[r]!.1 e k
        (together F x r) (together F y r))
    | .rad i j h =>
      let r := F.stage.size - 1
      let (frame,a,L) := P.rad F.stage[r]!.1 e (together F s[i]! r) (together F s[j]! r) h
      s := s.push (F.stage.size,a)
      F := ⟨F.stage.push (frame,L)⟩
  let x := s[t.lhs]!
  let y := s[t.rhs]!
  let r := max x.1 y.1
  return (F.stage[r]!.1, together F x r, together F y r)

/-! Rendering proofs -/

/-- A commutative ring as Lean expressions: its universe level, carrier type and instance. -/
structure RingData where
  /-- The universe level of the ring. -/
  u : Level
  /-- The expression for the carrier type. -/
  R : Expr
  /-- The expression for the ring instance. -/
  inst : Expr
deriving Inhabited

/-- Applies the constant `nm` to the carrier type and ring instance of `R`. -/
def RingData.app (R : RingData) (nm : Name) : Expr := mkApp2 (mkConst nm [R.u]) R.R R.inst

/-- Ring data together with expressions for the number of variables, the operations and the current
model. -/
structure Frame extends RingData where
  /-- The expression for the number of variables. -/
  n : Expr
  /-- The expression for the current `Ops` structure. -/
  ops : Expr
  /-- The expression for the current `Model`. -/
  m : Expr
deriving Inhabited

/-- The expressions for a ring element, its symbolic representative and the proof relating them. -/
structure Entry where
  /-- The expression for the ring element. -/
  x : Expr
  /-- The expression for the symbolic representative in the operations type. -/
  a : Expr
  /-- The expression proving that the representative represents the element. -/
  h : Expr
deriving Inhabited

/-- Applies the constant `nm` to the ring data, variable count, operations and model of a frame. -/
def Frame.th (F : Frame) (nm : Name) := mkApp3 (F.app nm) F.n F.ops F.m
/-- Applies the constant `nm` to the operations structure of a frame. -/
def Frame.op (F : Frame) (nm : Name) := mkApp (mkConst nm) F.ops
/-- The expression for the numeral `n` in the frame's operations. -/
def Frame.num (F : Frame) (n : Nat) := mkApp (F.op ``Ops.num) (mkRawNatLit n)

/-- Combines two entries by the binary operation lemma `nm`, with `x` and `y` supplying elements,
representatives and proofs. -/
def Frame.binary (F : Frame) (nm : Name) (x y : Entry) :=
  mkApp6 (F.th nm) x.x x.a y.x y.a x.h y.h

/-- The expression `Eq.refl true`, used to discharge a Boolean check by computation. -/
def pass := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Bounded recursion implementing `bin`; the first argument limits the depth. -/
def binAux (recursionLimit : Nat) (n : Nat) : Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if n ≤ 1 then mkConst ``Bin.one
    else mkApp (mkConst (if n % 2 == 0 then ``Bin.twice else ``Bin.plus)) (binAux bound (n / 2))

/-- The expression encoding the natural number `n` in binary. -/
def bin (n : Nat) : Expr :=
  binAux 1000000000 n
/-- Extends a frame by a quadratic radical `r`, returning the new frame, the entry for `r` and the
lift of old entries. -/
def Frame.extend (F : Frame) (r : Expr) (d c : Entry) (h : Expr) :
    Frame × Entry × (Entry → Entry) :=
  let mk nm := mkApp8 (F.th nm) r d.x d.a d.h c.x c.a c.h h
  let G := { F with ops := mkApp2 (F.op ``Ops.extBy) d.a c.a, m := mk ``Model.extend }
  let a := ⟨r, F.op ``Ops.rad, mk ``Model.rad⟩
  let up := mk ``Model.lift
  (G, a, fun x => ⟨x.x, mkApp (F.op ``Ops.lift) x.a, mkApp3 up x.x x.a x.h⟩)

/-- Builds the proof expression by interpreting the tape over the given atoms in the ring. -/
def render (R : RingData) (atoms : Array Expr) (t : Tape) : Expr :=
  let n := mkRawNatLit atoms.size
  let pushR := mkApp (mkConst ``push [R.u]) R.R
  let xs := atoms.foldr (mkApp2 pushR) (R.app ``fallback)
  let A : Frame := ⟨R,n,mkConst ``basic,mkApp2 (R.app ``interpret) n xs⟩
  let P : Player Frame Entry Id := {
    start := A
    base := fun e k => pure <| match k with
      | .atom i =>
        let l := mkRawNatLit i
        ⟨e,mkApp (mkConst ``atom) l, mkApp4 (R.app ``interpret_atom) n xs l pass⟩
      | .num 0 => ⟨e, A.num 0, A.th ``Model.zero⟩
      | .num 1 => ⟨e, A.num 1, A.th ``Model.one⟩
      | .num v => ⟨e, A.num v, mkApp (A.th ``Model.num) (mkRawNatLit v)⟩
    unary := fun F e k x => pure <| match k with
      | .neg => ⟨e, mkApp (F.op ``Ops.neg) x.a, mkApp3 (F.th ``Model.neg) x.x x.a x.h⟩
      | .pow 0 => ⟨e,F.num 1,mkApp (F.th ``Model.powZ) x.x⟩
      | .pow v =>
        let b := bin v
        ⟨e, mkApp2 (F.op ``Ops.pow) x.a b, mkApp4 (F.th ``Model.pow) x.x x.a b x.h⟩
    binary := fun F e k x y =>
      let (op,pf) := match k with
        | .add => (``Ops.add, ``Model.add)
        | .sub => (``Ops.diff, ``Model.sub)
        | .mul => (``Ops.mul, ``Model.mul)
      pure ⟨e, mkApp2 (F.op op) x.a y.a, F.binary pf x y⟩
    rad := Frame.extend
  }
  let (F,x,y) := (P.play t).run
  mkApp (F.binary ``Model.finish x y) pass

/-! Preflight the equality check. Meter total bit traffic heuristically. -/

namespace Sim

/-- A nested-pair tree whose leaves carry a size bound and an integer value. -/
inductive Tree
| scalar (mass : Nat) (signed : Int)
| pair (x y : Tree)
deriving Inhabited

/-- The sum of the size bounds over all leaves. -/
def Tree.mass : Tree → Nat
  | .scalar m _ => m
  | .pair a b => a.mass + b.mass

/-- Tests whether two trees have the same shape and equal integer values at the leaves. -/
def same : Tree → Tree → Bool
  | .scalar _ i, .scalar _ j => i == j
  | .pair a b, .pair c d => same a c && same b d
  | _,_ => false

/-- Negates the integer value at every leaf. -/
def Tree.neg : Tree → Tree
  | .scalar m i => .scalar m (-i)
  | .pair a b => .pair a.neg b.neg

/-- The monad of computations with a natural-number budget that may fail with an error message. -/
abbrev M := StateT Nat (Except String)

/-- Charges the budget by the bit length of `m`, failing if the computation would be too large. -/
def spend (m : Nat) : M Unit := do
  let s ← get
  let bits := m.log2 + 1
  if bits > s || bits > 2^24 then throw "kronecker check would be too large"
  set (s-bits)

/-- Builds a leaf with size bound `m` and value `i`, charging the budget for `m`. -/
def score (m : Nat) (i : Int) : M Tree := do
  spend m
  return .scalar m i

/-- Leafwise addition of two trees of the same shape, adding both size bounds and values. -/
def plus : Tree → Tree → M Tree
  | .scalar m i, .scalar n j => score (m+n) (i+j)
  | .pair a b, .pair c d => return .pair (← plus a c) (← plus b d)
  | _,_ => throw "stage mismatch"

/-- The zero, one and multiplication on trees at a given stage of radical adjunctions. -/
structure Level where
  /-- The zero tree of this stage. -/
  zero : Tree
  /-- The unit tree of this stage. -/
  one : Tree
  /-- Budgeted multiplication of trees at this stage. -/
  times : Tree → Tree → M Tree
deriving Inhabited

/-- The next stage: pairs representing `x + y*r` where `r^2 = d + c*r`. -/
def Level.more (L : Level) (d c : Tree) : Level where
  zero := .pair L.zero L.zero
  one := .pair L.one L.zero
  times a b := do
    let .pair x y := a | throw "stage mismatch"
    let .pair u v := b | throw "stage mismatch"
    let carry ← L.times y v
    let X ← plus (← L.times x u) (← L.times d carry)
    let Y ← plus (← plus (← L.times x v) (← L.times y u)) (← L.times c carry)
    return .pair X Y

/-- Binary powering; the second argument limits the depth. -/
def Level.powAux (L : Level) (recursionLimit : Nat) (x : Tree) (n : Nat) : M Tree :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if n == 0 then return L.one
    if n == 1 then return x
    let y ← L.powAux bound x (n / 2)
    let z ← L.times y y
    if n % 2 == 0 then return z
    L.times z x

/-- The `n`-th power of a tree under the stage's multiplication. -/
def Level.pow (L : Level) (x : Tree) (n : Nat) : M Tree :=
  L.powAux (n + 1) x n

/-- The tree interpreter at atom values `r`, computing size bounds and, on the final pass, integer
values. -/
def players (r : Array Nat) (last : Bool) : Player Level Tree M where
  start := {
    zero := .scalar 0 0
    one := .scalar 1 (if last then 1 else 0)
    times := fun
      | .scalar m i, .scalar n j => score (m*n) (i*j)
      | _,_ => throw "stage mismatch"
  }
  base _ k :=
    let x := match k with
      | .atom i => r[i]!
      | .num v => v
    score x (if last then x else 0)
  unary L _ k x := match k with
    | .neg => pure x.neg
    | .pow v => L.pow x v
  binary L _ k x y := match k with
    | .add => plus x y
    | .sub => plus x y.neg
    | .mul => L.times x y
  rad L _ d c _ := (L.more d c, .pair L.zero L.one, fun x => .pair x L.zero)

/-- Chooses evaluation points from the size bounds and checks that both sides of the tape agree
there. -/
def preflight (n : Nat) (t : Tape) : M Unit := do
  let mut r := Array.replicate n 1
  for i in [:n] do
    let (_, x, y) ← (players r false).play t
    let v := x.mass + y.mass + 1
    spend v
    r := r.set! i v
  let (_, x, y) ← (players r true).play t
  unless same x y do throw "not an identity"

end Sim

/-- The top-level form of an expression: numeral, unary or binary operation, inverse, division or
atom. -/
inductive Shape
| num (v : Nat)
| unary (k : Unary) (x : Expr)
| binary (k : Binary) (x y : Expr)
| inv (x : Expr)
| div (x y : Expr)
| atom

-- Assumes ordinary homogeneous operations and numerals.
/-- Classifies the head operation of an expression as a `Shape`. -/
def shape (e : Expr) : MetaM Shape := do
  if e.getAppNumArgs < 2 then return .atom
  let f := e.getAppFn.constName?.getD .anonymous
  let bop (k : Binary) (_ : Unit) := Shape.binary k e.appFn!.appArg! e.appArg!
  match f with
  | ``Neg.neg => return .unary .neg e.appArg!
  | ``HAdd.hAdd | ``Add.add => return bop .add ()
  | ``HSub.hSub | ``Sub.sub => return bop .sub ()
  | ``HMul.hMul | ``Mul.mul => return bop .mul ()
  | ``Inv.inv => return .inv e.appArg!
  | ``HDiv.hDiv | ``Div.div => return .div e.appFn!.appArg! e.appArg!
  | ``HPow.hPow | ``Pow.pow =>
    if !(e.getArg! 1).isConstOf ``Nat then return .atom
    let some n := e.appArg!.consumeMData.nat? <|> e.appArg!.consumeMData.rawNatLit? | return .atom
    if n > 2^20 then throwError "huge exponent"
    return .unary (.pow n) e.appFn!.appArg!
  | ``OfNat.ofNat =>
    let some v := (e.getArg! 1).rawNatLit? | return .atom
    return .num v
  | ``Zero.zero => return .num 0
  | ``One.one => return .num 1
  | _ => return .atom

/-- Head beta-reduces an expression and strips its metadata. -/
def trim (e : Expr) := e.headBeta.consumeMData

/-- The parser state: tape nodes, a map of already visited expressions and the list of atoms. -/
structure Gather where
  /-- The tape nodes collected so far. -/
  nodes : Array (Expr × Instr) := #[]
  /-- The node index assigned to each visited expression. -/
  seen : Std.HashMap Expr Nat := {}
  /-- The atoms found so far. -/
  atoms : Array Expr := #[]

/-- The `MetaM` monad with a `Gather` parsing state. -/
abbrev M := StateT Gather MetaM

/-- Appends a node for expression `e` with instruction `i` and returns its index. -/
def mark (e : Expr) (i : Instr) : M Nat := do
  let a := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push (e,i), seen := s.seen.insert e a }
  return a

/-- Bounded recursion implementing `parse`; the first argument limits the depth. -/
def parseAux (recursionLimit : Nat) (e : Expr) : M Nat :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let e := trim e
    if let some i := (← get).seen[e]? then return i
    match ← shape e with
    | .num v => mark e (.base (.num v))
    | .unary k x => mark e (.unary k (← parseAux bound x))
    | .binary k x y => mark e (.binary k (← parseAux bound x) (← parseAux bound y))
    | _ =>
      let i := (← get).atoms.size
      if i ≥ 20 then throwError "too many atoms"
      modify fun s => {s with atoms := s.atoms.push e}
      mark e (.base (.atom i))

/-- Parses an expression into tape nodes and returns the index of its root. -/
def parse (e : Expr) : M Nat :=
  parseAux 1000000000 e
/-- Adds a quadratic radical from a proof of `r^2 = d + c*r`, or of `r^2 = d`, to the tape. -/
def adjoin (R : RingData) (prf l rhs : Expr) : M Unit := do
  let .unary (.pow 2) r ← shape (trim l) | throwError "expected radical square"
  let r := trim r
  let mut full := none
  if let .binary .add d t ← shape (trim rhs) then
    if let .binary .mul c v ← shape (trim t) then
      if r == trim v then full := some (d,c)
  let (d, c, pf) ← match full with
    | some (d,c) => pure (d,c,prf)
    | _ => pure (rhs, ← mkNumeral R.R 0, mkApp3 (R.app ``simple) r rhs prf)
  discard <| mark r (.rad (← parse d) (← parse c) pf)

/-- Builds the `RingData` of a type `R` by synthesizing its commutative ring instance. -/
def ringData (R : Expr) : MetaM RingData := do
  let u ← getDecLevel R
  return ⟨u,R, ← synthInstance (mkApp (mkConst ``CommRing [u]) R)⟩

/-- Proves `l = r` in the ring `R` modulo at most three radical relations, returning the proof
expression. -/
def run (R l r : Expr) (rads : Array (Expr × Expr × Expr)) : MetaM Expr := do
  if rads.size > 3 then throwError "too many radicals"
  let R ← ringData R
  let action : M (Nat × Nat) := do
    for (pf,x,y) in rads do adjoin R pf x y
    return (← parse l, ← parse r)
  let ((x,y), s) ← action.run {}
  let t := (⟨s.nodes,x,y⟩ : Tape)
  if let .error msg := Sim.preflight s.atoms.size t (128 * 1024 * 1024) then
    throwError "{msg}; atoms {s.atoms}"
  return render R s.atoms t

-- Canonicalize atoms within a collection of inputs before parsing.
/-- A state recording stamped expressions and the distinct atoms encountered. -/
structure Stamp where
  /-- The cache from expressions to their stamped forms. -/
  table : Std.HashMap Expr Expr := {}
  /-- The distinct atoms, up to definitional equality at instance transparency. -/
  atoms : Array Expr := #[]

/-- The `MetaM` monad with a `Stamp` state. -/
abbrev Mark := StateT Stamp MetaM

/-- Returns the registered atom definitionally equal to `e`, adding `e` as a new atom if there is
none. -/
def stampAtom (e : Expr) : Mark Expr := do
  for x in (← get).atoms do
    if ← withTransparency .instances <| withNewMCtxDepth <| isDefEq x e then return x
  if (← get).atoms.size ≥ 256 then throwError "too many atoms"
  modify fun s => {s with atoms := s.atoms.push e}
  return e

/-- Bounded recursion implementing `stamp`; the first argument limits the depth. -/
def stampAux (recursionLimit : Nat) (field : Bool) (e : Expr) : Mark Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let e := trim e
    if let some x := (← get).table[e]? then return x
    let x ← match ← shape e with
    | .num _ => pure e
    | .unary .neg a => pure <| mkApp e.appFn! (← stampAux bound field a)
    | .unary (.pow _) a => pure <| mkApp2 e.appFn!.appFn! (← stampAux bound field a) e.appArg!
    | .binary _ a b =>
      pure <| mkApp2 e.appFn!.appFn! (← stampAux bound field a) (← stampAux bound field b)
    | .inv a =>
      if field then pure <| mkApp e.appFn! (← stampAux bound field a)
      else stampAtom e
    | .div a b =>
      if field then
        pure <| mkApp2 e.appFn!.appFn! (← stampAux bound field a) (← stampAux bound field b)
      else stampAtom e
    | .atom => stampAtom e
    modify fun s => {s with table := s.table.insert e x}
    return x

/-- Rewrites an expression so that equal atoms are represented identically; `field` selects the
field mode. -/
def stamp (field : Bool) (e : Expr) : Mark Expr :=
  stampAux 1000000000 field e
/-- Stamps the atoms of an equation and its radical relations, then calls `run` to prove it. -/
def stampedRun (ty : Expr) (rads : Array Expr) : MetaM Expr := do
  let some (R,l,r) := (trim ty).eq? | throwError "expected equation"
  let task : Mark Expr := do
    let args ← rads.mapM fun pf => do
      let eq ← instantiateMVars (← inferType pf)
      let some (_,a,b) := (trim eq).eq? | throwError "expected radical equation"
      return (pf, ← stamp false a, ← stamp false b)
    run R (← stamp false l) (← stamp false r) args
  task.run' {}

open Elab.Tactic

/-- Elaborates an array of term syntax into expressions with metavariables instantiated. -/
def parseArgs (ts : Array (TSyntax `term)) : TacticM (Array Expr) :=
  ts.mapM fun t => do
    let p ← elabTermEnsuringType t none
    instantiateMVars p

/-- Close a polynomial identity (syntactic operations, some defeq on atoms). Intended for few
variables,
where an adaptive Kronecker substitution is fast. Assumes standard homogenous
commutative-ring operations and numerals defeq to the usual ones from CommRing.
Unsupported semantically or syntactically unusual instances/operators may produce
kernel errors.

Optional `kron_eq [h1,h2]` etc.: equations of form `r^2 = d` or
`r^2 = d + c * r`, monic quadratic relations, first radical adjoined first. -/
syntax "kron_eq" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| kron_eq $[[$hs,*]]?) => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let proof ← stampedRun t (← parseArgs (hs.map (·.getElems) |>.getD #[]))
  g.assign (← mkAuxTheorem t proof)
  replaceMainGoal []

end Kron.Meta
end OAI.NumberTheory.RankCircuits.XL.EC
