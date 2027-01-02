/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Chase.Facts
public meta import Std.Data.HashMap.Basic

/-!
# Input diagrams and congruence closure

During preprocessing we discover the terms that will participate in the chase,
along with their operation signatures and the goals and hypotheses. These use
only four sorts, in one sheet. Once these are fixed, we close the equalities
of terms under congruence, giving the actual input to the chase. E.g., each
arrow node yields a predicate for chasing with that arrow—but we identify
those predicates across the congruence classes.

We try to keep conversion costs low also at kernel checking time. E.g.,
for an equality obtained up to definitional equality we can insert a step
to give the exact syntactic form, helping with kernel defeq caching and
avoiding accumulating complex conversions. It's also good to avoid reducing
structure projections underneath defeq—even just two versions of `x ∈ U`
with different instance arguments could potentially lead to expensive
unfoldings of the cut `U`. We use bridges to change heads.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean

/-- The four sorts of terms handled by the chase: objects, cuts, arrows and elements. -/
inductive Kind where
  | ob | cut | arr | el
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The name of the sheet type corresponding to a sort. -/
def Kind.name : Kind → Name
  | .ob => `OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
  | .cut => `OAI.NumberTheory.BSD.RADCOM.Sheet.Cut
  | .arr => `OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
  | .el => `OAI.NumberTheory.BSD.RADCOM.Sheet.El

/-- The type expression of a sort in the current sheet. -/
def Ctx.ty (c : Ctx) (k : Kind) : Expr := mkApp (mkConst k.name) c.sheet

/-- The constant `Sheet.name` applied to the current sheet. -/
def Ctx.fn (c : Ctx) (name : Name) : Expr :=
  mkApp (mkConst (`OAI.NumberTheory.BSD.RADCOM.Sheet ++ name)) c.sheet

/-- The expression for the source of an arrow `f`. -/
def Ctx.src (c : Ctx) (f : Expr) := mkApp (c.fn `Arr.src) f
/-- The expression for the target of an arrow `f`. -/
def Ctx.tgt (c : Ctx) (f : Expr) := mkApp (c.fn `Arr.tgt) f

/-- The constant of the given name in the chase certificate namespace. -/
def certConst (name : Name) : Expr :=
  mkConst (`OAI.NumberTheory.BSD.RADCOM.Chase.Cert ++ name)

/-- The named constant instantiated at universe level `1`. -/
def eqConst (name : Name) : Expr := mkConst name [Level.one.succ]

/-- The reflexivity proof `Eq.refl x` in type `α`. -/
def eqRefl (α x : Expr) : Expr := mkApp2 (eqConst ``Eq.refl) α x

/-- Wraps an equality proof with the certificate `asEq` for `x = y`. -/
def castEqProof (α x y proof : Expr) : Expr :=
  mkApp4 (certConst `asEq) α x y proof

/-- Equality in a type in `Type 1`. Omit proof *only* for syntactic equality. -/
structure Path where
  /-- The type in which the equality holds. -/
  ty : Expr
  /-- The left-hand side of the equality. -/
  lhs : Expr
  /-- The right-hand side of the equality. -/
  rhs : Expr
  /-- The equality proof, or `none` when the sides are syntactically equal. -/
  proof? : Option Expr
  /-- Proof (if any) is oriented rhs-to-lhs. -/
  rev : Bool
  deriving Inhabited

namespace Path

/-- The equality proof represented by a path, symmetrised if reversed, or reflexivity if trivial. -/
def proof (p : Path) : Expr :=
  match p.proof? with
  | some h =>
    if p.rev then mkApp4 (eqConst ``Eq.symm) p.ty p.rhs p.lhs h
    else h
  | none => eqRefl p.ty p.lhs

/-- The trivial path from `x` to itself. -/
def refl (ty x : Expr) : Path := ⟨ty, x, x, none, false⟩

/-- The path given by a proof `h` of `x = y`. -/
def ofProof (ty x y h : Expr) : Path := ⟨ty, x, y, some h, false⟩

/-- A path between definitionally equal terms `x` and `y`, trivial when they are syntactically
equal. -/
def conv (ty x y : Expr) : Path :=
  if x == y then refl ty x
  else ofProof ty x y (castEqProof ty x y (eqRefl ty x))

/-- The reversed path. -/
def symm (p : Path) : Path := ⟨p.ty, p.rhs, p.lhs, p.proof?, !p.rev⟩

/-- Concatenation of two equality paths. -/
def trans (p q : Path) : Path :=
  match p.proof?, q.proof? with
  | none, _ => q
  | _, none => p
  | some h, some k =>
    if p.lhs == q.rhs then refl p.ty p.lhs
    else
      let t := eqConst ``Eq.trans
      if p.rev && q.rev then
        (ofProof p.ty q.rhs p.lhs (mkApp6 t p.ty q.rhs p.rhs p.lhs k h)).symm
      else
        let f := if p.rev then certConst `trans_l else if q.rev then certConst `trans_r else t
        ofProof p.ty p.lhs q.rhs (mkApp6 f p.ty p.lhs p.rhs q.rhs h k)

/-- The congruence path for applying equal functions to equal arguments. -/
def cong (out : Expr) (f x : Path) : Path :=
  let proof? :=
    if f.proof?.isNone then
      if x.proof?.isNone then none
      else some (mkApp6 (certConst `arg) x.ty out f.lhs x.lhs x.rhs x.proof)
    else some (mkAppN (certConst `cong)
      #[x.ty, out, f.lhs, f.rhs, f.proof, x.lhs, x.rhs, x.proof])
  ⟨out, mkApp f.lhs x.lhs, mkApp f.rhs x.rhs, proof?, false⟩

/-- Iterated congruence, applying a path of functions to a list of argument paths. -/
def congList (out : Expr) (f : Path) (args : List Path) : Path :=
  go f args
where
  go (f : Path) (args : List Path) : Path :=
    match args with
    | [] => { f with ty := out }
    | a :: args =>
      go (cong f.ty.bindingBody! f a) args

end Path

/-! ## Diagrams -/

/-- The index of a node in a diagram. -/
abbrev Idx := Nat

/-- A diagram node: a term together with its sort. -/
structure Node where
  /-- The sort of the node. -/
  kind : Kind
  /-- The term represented by the node. -/
  e : Expr
  deriving BEq, Hashable, Inhabited

/-- Operations with special chase rules. Composite operations like pairing
are handled during parsing (before input to the chase). -/
inductive Op where
  | other
  | full | bot | inf | sup | map | comap
  | plus | fst | snd | inl | inr
  | id | zero | comp | neg | add
  | eZero | eNeg | eAdd | eSub | apply
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The lookup key of an operation application: operation, result sort, function and argument
indices. -/
structure SigKey where
  /-- The operation being applied. -/
  op : Op
  /-- The sort of the result. -/
  kind : Kind
  /-- The function expression being applied. -/
  fn : Expr
  /-- The node indices of the arguments. -/
  args : List Idx
  deriving BEq, Hashable, Inhabited

/-- A node presented as an operation applied to other nodes, with the proving path. -/
structure Signature where
  /-- The index of the node presented by this signature. -/
  i : Idx
  /-- The operation, sort, function and argument indices of the application. -/
  key : SigKey
  /-- Equality of `i` to `fn args`. -/
  path : Path
  deriving Inhabited

/-- Hypotheses fed to the chase: cut inclusion, disequality or membership, each with its proof. -/
inductive Hyp where
  | le (u v : Idx) (proof : Expr)
  | ne (x y : Idx) (proof : Expr)
  | mem (x u : Idx) (proof : Expr)
  deriving Inhabited

/-- Chase goals: equality, inclusion, membership, their combinations with proof constructors, or
already proved. -/
inductive Goal where
  | eq (i j : Idx)
  | le (u v : Idx)
  | mem (x u : Idx)
  | mk1 (g : Goal) (f : Expr → Expr)
  | mk2 (g h : Goal) (f : Expr → Expr → Expr)
  | done (proof : Expr)
  deriving Inhabited

/-- The input diagram: term nodes with their index, operation signatures, equations and hypotheses.
-/
structure Diagram where
  /-- The proof context, holding the chosen sheet. -/
  c : Ctx
  /-- The array of term nodes. -/
  nodes : Array Node := #[]
  /-- The lookup table from nodes to their indices. -/
  index : Std.HashMap Node Idx := {}
  /-- The operation signatures among the nodes. -/
  signatures : Array Signature := #[]
  /-- The equations between node indices, each with its proving path. -/
  eqs : Array (Idx × Idx × Path) := #[]
  /-- The hypotheses collected from the input. -/
  hyps : Array Hyp := #[]
  deriving Inhabited

namespace Diagram
/-- The sort of the node at index `i`. -/
def kind (d : Diagram) (i : Idx) : Kind := d.nodes[i]!.kind
/-- The expression at index `i`. -/
def e (d : Diagram) (i : Idx) : Expr := d.nodes[i]!.e
/-- The type of the node at index `i`. -/
def ty (d : Diagram) (i : Idx) : Expr := d.c.ty (d.kind i)
/-- Both endpoint nodes mandatory for every arrow. -/
def src (d : Diagram) (i : Idx) : Idx := d.index[Node.mk .ob (d.c.src (d.e i))]!
/-- The index of the node for the target of the arrow at index `i`. -/
def tgt (d : Diagram) (i : Idx) : Idx := d.index[Node.mk .ob (d.c.tgt (d.e i))]!
end Diagram

/-! ## Congruence -/

/-- Finite map sending each node to the representative. -/
structure ToRep where
  /-- The index of the representative node. -/
  rep : Idx
  /-- The equality path connecting the node with its representative. -/
  path : Path
  deriving Inhabited

/-- The trivial link representing node `i` by itself. -/
def ToRep.self (d : Diagram) (i : Idx) : ToRep :=
  ⟨i, .refl (d.ty i) (d.e i)⟩

/-- The congruence closure of a diagram: representative links, deduplicated signatures and
representatives. -/
structure CC where
  /-- The underlying input diagram. -/
  d : Diagram
  /-- The link from each node to its representative. -/
  links : Array ToRep
  /-- Deduplicated signatures on representatives. -/
  signatures : Array Signature
  /-- The indices of the representative nodes. -/
  reps : Array Idx
  deriving Inhabited

namespace CC
/-- The representative of node `i`. -/
def rep (cc : CC) (i : Idx) := cc.links[i]!.rep
/-- The equality path linking node `i` to its representative. -/
def path (cc : CC) (i : Idx) := cc.links[i]!.path

/-- Equality of nodes via their common representative. -/
def between (cc : CC) (i j : Idx) : Path :=
  if i == j then .refl (cc.d.ty i) (cc.d.e i)
  else (cc.path i).trans (cc.path j).symm

/-- Simple union-find. -/
private inductive Cell where
  | root (size : Nat)
  | child (parent : Idx) (path : Path)

private instance : Inhabited Cell := ⟨.root 0⟩

private abbrev UF := Array Cell

/-- Bounded recursion implementing `rootIdx`; the first argument limits the depth. -/
private def rootIdxAux (recursionLimit : Nat) (u : UF) (i : Idx) : Idx :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    match u[i]! with
    | .root _ => i
    | .child j _ => rootIdxAux bound u j

private def rootIdx (u : UF) (i : Idx) : Idx :=
  rootIdxAux 1000000000 u i
/-- Bounded recursion implementing `find`; the first argument limits the depth. -/
private def findAux (recursionLimit : Nat) (d : Diagram) (u : UF) (i : Idx) : ToRep :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    match u[i]! with
    | .root _ => .self d i
    | .child j h =>
      let v := findAux bound d u j
      ⟨v.rep, h.trans v.path⟩

private def find (d : Diagram) (u : UF) (i : Idx) : ToRep :=
  findAux 1000000000 d u i
private def mass (u : UF) (i : Idx) : Nat :=
  match u[i]! with
  | .root n => n
  | .child .. => 0

private def merge (d : Diagram) (u : UF) (i j : Idx) (h : Path) : UF :=
  let a := find d u i
  let b := find d u j
  if a.rep == b.rep then u
  else
    let m := mass u a.rep
    let n := mass u b.rep
    let p := (a.path.symm.trans h).trans b.path
    if m < n || (m == n && (d.e b.rep).approxDepth < (d.e a.rep).approxDepth) then
      (u.set! b.rep (.root (m+n))).set! a.rep (.child b.rep p)
    else
      (u.set! a.rep (.root (m+n))).set! b.rep (.child a.rep p.symm)

private def key (u : UF) (s : Signature) : SigKey :=
  { s.key with args := s.key.args.map (rootIdx u) }

/-- Equality from node `s.i` to application with arguments replaced by their reps. -/
private def toCanonical (get : Idx → Path) (s : Signature) : Path :=
  let args := s.key.args.map get
  let ty := args.foldr (fun p t => mkForall `x .default p.ty t) s.path.ty
  s.path.trans (.congList s.path.ty (.refl ty s.key.fn) args)

/-- One pass of congruence closure. Retain old keys; collisions on them are
still valid equalities. -/
private def pass (d : Diagram) (u : UF) : Bool × UF := Id.run do
  let mut seen : Std.HashMap SigKey Signature := {}
  let mut changed := false
  let mut u := u
  for s in d.signatures do
    let k := key u s
    if let some t := seen[k]? then
      if rootIdx u s.i != rootIdx u t.i then
        let get := fun i => (find d u i).path
        let h := (toCanonical get s).trans (toCanonical get t).symm
        u := merge d u s.i t.i h
        changed := true
    else
      seen := seen.insert k s
  return (changed, u)

private def finish (d : Diagram) (u : UF) : CC := Id.run do
  let indices := Array.range d.nodes.size
  let links := indices.map (find d u)
  let reps := indices.filter (fun i => i == links[i]!.rep)
  let mut seen : Std.HashMap SigKey Unit := {}
  let mut signatures := #[]
  for s in d.signatures do
    let k := key u s
    if seen.contains k then continue
    seen := seen.insert k ()
    let p := toCanonical (fun i => links[i]!.path) s
    let l := links[s.i]!
    signatures := signatures.push ⟨l.rep, k, l.path.symm.trans p⟩
  return { d, links, reps, signatures }

/-- Computes the congruence closure of a diagram by merging its equations and propagating
congruences. -/
def close (d : Diagram) : CC := Id.run do
  let mut u : UF := Array.replicate d.nodes.size (.root 1)
  for (i, j, h) in d.eqs do
    u := merge d u i j h
  for _ in [:d.nodes.size] do
    let (changed, v) := pass d u
    u := v
    if !changed then break
  return finish d u

end CC

end OAI.NumberTheory.BSD.RADCOM.Chase
