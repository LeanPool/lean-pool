/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.L.Mask
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Search

/-!
Certificate construction and constraint database. Each variable is a monic
polynomial. Each (non-unit) constraint a union of boxes on signs of
a tuple of (not necessarily distinct) variables.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof

/-- The complement of the three-bit mask `d`. -/
@[inline] def complD (d : Nat) : Nat := 7 ^^^ d

/-- The full three-bit sign mask `7`. -/
def topMask := 7

/-- LP-relevant sign fact, or none for diseq, ⊤. Returns kind and whether on minus. -/
def kind? : Nat → Option (Kind × Bool)
| 1 => some (.gt, false)
| 2 => some (.gt, true)
| 4 => some (.eq, false)
| 5 => some (.ge, false)
| 6 => some (.ge, true)
| _ => none

/-- Evidence of sign restriction D x d, dependencies by trail index. -/
structure Ev extends Cert where
  /-- The vector of the variable whose sign is restricted by this evidence. -/
  p : Vec
  /-- The sign restriction `d` that the evidence establishes for `p`. -/
  d : Nat
deriving Inhabited

/-- Builds the proof expression stating that the variable `p` lies in the domain mask `d`. -/
def dom (p : Vec) (d : Nat) : Build Expr := do ap ``D #[← vl p, mkRawNatLit d]

namespace Ev

/-- placeholder evidence, used in building certificates -/
def abstracted (p : Vec) (d : Nat) (x : Expr) (deps := 0) : Ev :=
  ⟨⟨pure x, deps⟩, p, d⟩

/-- The trivial evidence allowing every sign for `p`. -/
def top (p : Vec) : Ev :=
  ⟨{pf := do ap ``topD #[← vl p]}, p, topMask⟩

/-- The evidence `a` with its proof term memoised under the name `k`. -/
def memo (k : Name) (a : Ev) : Ev :=
  {a with pf := a.pf.memo k}

/-- Converts a fact into evidence with the sign mask of its relation kind. -/
def ofFact (f : Fact) : Ev :=
  ⟨⟨do ap ``packD #[← vl f.p, kindExpr f.kind, ← f.pf], f.deps⟩, f.p, maskOf f.kind⟩

/-- Evidence for the negated polynomial, with the sign mask swapped. -/
def neg (a : Ev) : Ev :=
  let p := -a.p
  { a with p, d := swapD a.d, pf := do
      ap ``negD #[← vl a.p, ← vl p, mkRawNatLit a.d, ← addOk a.p p, ← a.pf] }

/-- nonzero scaling -/
def scale (a : Ev) (r : Rat) : Ev :=
  let a := if r < 0 then a.neg else a
  let r := if r < 0 then -r else r
  if r == 1 then a
  else
    let p := Vec.scale r a.p
    { a with p, pf := do
        let c := Vec.const r
        ap ``posScaleD #[← vl a.p, ← vl p, ← vl c, mkRawNatLit a.d,
          ← (Fact.pos r).pf, ← mulOk a.p c, ← a.pf] }

/-- Extracts a fact from evidence when its mask corresponds to a relation kind, negating if needed.
-/
def fact? (a : Ev) : Option Fact := do
  let (k, flip) ← kind? a.d
  let a := if flip then a.neg else a
  some ⟨⟨a.p, k⟩, ⟨do ap ``unpackD #[← vl a.p, kindExpr k, ← a.pf], a.deps⟩⟩

/-- The contradiction certificate obtained from evidence with an empty sign mask. -/
def bot (a : Ev) : Cert :=
  ⟨do ap ``botD #[← vl a.p, ← a.pf], a.deps⟩

/-- Combines two pieces of evidence by intersecting their sign masks. -/
def meet (a b : Ev) : Ev :=
  let d := a.d &&& b.d
  if d == a.d then a
  else if d == b.d then b
  else
    ⟨⟨do ap ``intersect #[← vl a.p, mkRawNatLit a.d, mkRawNatLit b.d,
      ← a.pf, ← b.pf], a.deps ||| b.deps⟩, a.p, d⟩

/-- Weakens evidence to the sign mask `d`. -/
def relax (a : Ev) (d : Nat) : Ev :=
  if d == a.d then a
  else {a with d, pf := do ap ``weaken #[← vl a.p, mkRawNatLit a.d, mkRawNatLit d, rflTrue, ← a.pf]}

/-- Refute domain d (Cert proof of False given witness x). -/
def learn (p : Vec) (d : Nat) (x : Expr) (r : Cert) : Ev :=
  ⟨⟨do
      ap ``refute #[← vl p, mkRawNatLit d,
        mkLambda `h .default (← dom p d) ((← r.pf).abstract #[x])],
    r.deps⟩, p, complD d⟩

end Ev

/-! ### Boxes -/

/-- Row in table -/
structure Stub extends Row where
  /-- The natural number identifier attached to the row. -/
  id : Nat
deriving Inhabited

/-- The set of cases of the stub whose sign is permitted by the mask `d`, as a bitmask. -/
@[inline] def Stub.allows (r : Stub) (d : Nat) : Nat :=
  (if d &&& 1 != 0 then r.p else 0) |||
  (if d &&& 2 != 0 then r.n else 0) |||
  (if d &&& 4 != 0 then r.z else 0)

/-- The union of the positive, negative and zero case masks of a stub. -/
@[inline] def Stub.all (r : Stub) : Nat := r.p ||| r.n ||| r.z

/-- The sign mask consisting of the signs compatible with some case in `cases`. -/
@[inline] def Stub.pull (r : Stub) (cases : Nat) : Nat :=
  (if cases &&& r.p != 0 then 1 else 0) + (if cases &&& r.n != 0 then 2 else 0) +
  (if cases &&& r.z != 0 then 4 else 0)

/-- Union of boxes constraint. Possible cases are bits in full; inconsistency when
no case compatible with sign domains in all coords. Each row's union contained in full.
To use the inconsistent certificate we pass evidence with **nonempty** domains. -/
structure Box where
  /-- The rows of the box constraint, each carrying a variable identifier. -/
  rs : Array Stub
  /-- A natural number `full` stored with the rows of the box constraint. -/
  full : Nat
  /-- Given evidence for domains obstructing all cases, proof of False.
  Proof may use any of the evidence. -/
  inconsistent : Array Ev → Build Expr
deriving Inhabited

/-- The contradiction certificate showing that the box is inconsistent with the evidence array. -/
def Box.conflict (b : Box) (hs : Array Ev) : Cert :=
  ⟨b.inconsistent hs, hs.foldl (fun d e => d ||| e.deps) 0⟩

/-- Make a clause: the listed (id, domain) restrictions cannot hold together.
The clause certificate converts input evidence on those domains to False.
-/
def nogood (ds : Array (Nat × Nat)) (conflict : Array Ev → Build Expr) : Box :=
  let full := (1 <<< ds.size) - 1
  let rs : Array Stub := ds.mapIdx fun i (id, d) =>
    let missing := full ^^^ (1 <<< i)
    ⟨⟨if d &&& 1 != 0 then missing else full,
      if d &&& 2 != 0 then missing else full,
      if d &&& 4 != 0 then missing else full⟩, id⟩
  ⟨rs, full, fun es =>
    -- To exclude case i, row i domain must be subset of listed
    conflict <| ds.zipWith (fun (_, d) e => e.relax d) es⟩

/-- Constraint database of monic variables, watch lists, unit evidence and box constraints. -/
structure DB where
  /-- The database variables, each a monic polynomial given as a vector. -/
  vars : Array Vec := #[]
  /-- The watch lists of the database, an array of lists of natural number indices. -/
  watch : Array (List Nat) := #[]
  /-- The map from a variable vector to its natural number identifier. -/
  ids : Std.HashMap Vec Nat := {}
  /-- The unit constraints, each a natural number paired with sign evidence. -/
  units : Array (Nat × Ev) := #[]
  /-- The box constraints stored in the database. -/
  boxes : Array Box := #[]
deriving Inhabited

/-- Adds a box constraint to the database and registers it in the watch lists of its variables. -/
def DB.append (s : DB) (b : Box) : DB :=
  let i := s.boxes.size
  let s := b.rs.foldl (fun s r =>
    { s with watch := s.watch.modify r.id (i :: ·) }) s
  { s with boxes := s.boxes.push b }

/-- The monad for registering constraints: a state monad over the database. -/
abbrev Register := StateT DB Work

/-- Appends a box constraint to the database. -/
def pushBox (b : Box) : Register Unit :=
  modify (·.append b)

/-- A reference to a database variable together with a rational scaling factor. -/
structure Ref where
  /-- The identifier of the referenced database variable. -/
  id : Nat
  /-- The rational factor such that the requested variable is `r` times the representative. -/
  r : Rat -- requested variable is this multiple of the representative
deriving Inhabited

/-- Swaps the sign mask `d` when the reference has a negative factor. -/
def Ref.turn (f : Ref) (d : Nat) : Nat :=
  if f.r < 0 then swapD d else d

/-- The stub for a reference's variable, with positive and negative cases swapped when its factor is
negative. -/
def Ref.stub (f : Ref) (t : Row) : Stub :=
  ⟨if f.r < 0 then ⟨t.n,t.p,t.z⟩ else t, f.id⟩

/-- Returns the index of the monic polynomial `p`, adding it as a new variable if absent. -/
def monic (p : Vec) : Register Nat := do
  if let some i := (← get).ids[p]? then return i
  let i := (← get).vars.size
  modify fun s => {s with vars := s.vars.push p, watch := s.watch.push [], ids := s.ids.insert p i}
  return i

/-- Normalises `p` to monic form and returns a reference to it with its scaling factor. -/
def intern (p : Vec) : Register Ref := do
  let (q, r) := p.monic
  return ⟨← monic q, r⟩

/-- Records evidence as a unit constraint on its monic variable. -/
def addUnit (e : Ev) : Register Unit := do
  let a ← intern e.p
  modify fun s => {s with units := s.units.push (a.id, e.scale a.r.inv)}

/-- Records a fact as a unit constraint. -/
def fact (f : Fact) : Register Unit := addUnit (.ofFact f)

/-- Registers a two-literal disjunction as a constraint on its interned variables. -/
def registerClause (c : Clause) : Register Unit := do
  let p := c.a.p
  let q := c.b.p
  let i ← intern p
  let j ← intern q
  let a := i.turn (complD (maskOf c.a.kind))
  let b := j.turn (complD (maskOf c.b.kind))
  let conflict : Ev → Ev → Build Expr := fun u v => do
    ap ``orClash #[← vl p, ← vl q, kindExpr c.a.kind, kindExpr c.b.kind,
      ← c.pf, ← (u.scale i.r).pf, ← (v.scale j.r).pf]
  if i.id == j.id then
    if a &&& b != 0 then
      pushBox <| nogood #[(i.id, a &&& b)] fun es =>
        conflict (es[0]!.relax a) (es[0]!.relax b)
  else
    pushBox <| nogood #[(i.id,a), (j.id,b)] fun es => conflict es[0]! es[1]!

/-- Register a product pair (IDs for monic nonconstant polynomials). -/
def product (i j : Nat) : Register Unit := do
  let x := (← get).vars[i]!
  let y := (← get).vars[j]!
  spend (1+x.size*y.size)
  if i == j then fact (.sq x)
  let z := x*y
  let k ← intern z
  pushBox ⟨#[⟨Product.left,i⟩, ⟨Product.right,j⟩, k.stub Product.out], 63, fun es => do
    let a := es[0]!
    let b := es[1]!
    let c := es[2]!.scale k.r
    ap ``Product.conflict #[← vl x, ← vl y, ← vl z, ← mulOk x y,
      mkRawNatLit a.d, mkRawNatLit b.d, mkRawNatLit c.d,
      ← a.pf, ← b.pf, ← c.pf, rflTrue]⟩

end OAI.NumberTheory.RankCircuits.Cash.L
