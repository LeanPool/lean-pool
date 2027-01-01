/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.Peak
import Mathlib.Tactic.Ring

/-!
# Preparing clauses as input for the FM solver

Read off the short clauses from lemma applications (Arithmetic).
Given a variable order, sort each row by insertion and prepare the initial clauses.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

namespace Order

theorem ins (k : ℤ) (x r t s : ℝ) (h : r = t) (g : dot k x t = s) : dot k x r = s :=
  h.symm ▸ g

theorem zero (x r : ℝ) : dot 0 x r = r := by simp [dot_eq]

theorem step (k l : ℤ) (x y r s : ℝ) (h : dot k x r = s) :
    dot k x (dot l y r) = dot l y s := by rw [← h]; simp only [dot_eq]; ring

theorem add (k l m : ℤ) (x r : ℝ) (e : k + l = m) :
    dot k x (dot l x r) = dot m x r := by
  rw [← e]
  simp only [dot_eq, Int.cast_add]
  ring

theorem del (k l : ℤ) (x r : ℝ) (e : k + l = 0) :
    dot k x (dot l x r) = r :=
  (add k l 0 x r e).trans (zero ..)

theorem restore (b : Bool) (c : ℤ) (x y : ℝ) (e : x = y) :
    Miss b (dot c dotU y) → Miss b (dot c dotU x) := by rw [e]; exact id

end Order

open Lean FM

meta section

/-- Inserts the term `(x, k)` into a coefficient list sorted by decreasing variable, adding
coefficients and dropping zeros. -/
def ins (x : Nat) (k : Int) : Vec → Vec
  | [] => [(x, k)]
  | (y, l) :: r =>
    if x > y then (x, k) :: (y, l) :: r
    else if x < y then (y, l) :: ins x k r
    else if k + l == 0 then r
    else (x, k + l) :: r

/-- Adds `k` times variable `x` to a sorted coefficient list, doing nothing if `k = 0`. -/
def add (x : Nat) (k : Int) (r : Vec) := if k == 0 then r else ins x k r

/-- Sorts a coefficient list by decreasing variable index, combining repeated variables. -/
def sort (l : Vec) : Vec := l.foldr (fun (x, k) => add x k) []

/-- The reflexivity proof of a real number expression. -/
def same := reflOf ``Real

/-- The proof term that adding a term to a linear form agrees with sorted insertion by `ins`. -/
def addProof (v : Vars) (x : Nat) (k : Int) (r : Vec) : Expr :=
  let X := v[x]!.expr
  if k == 0 then mkApp2 (mkConst ``Order.zero) X (vecExpr v r)
  else if r.isEmpty || x > r.head!.1 then same (vecExpr v ((x, k) :: r))
  else match r with
  | [] => unreachable!
  | (y, l) :: t =>
    if x < y then
      mkApp7 (mkConst ``Order.step) (enc k) (enc l) X v[y]!.expr (vecExpr v t)
        (vecExpr v (ins x k t)) (addProof v x k t)
    else
      let m := enc (k + l)
      let e := reflOf ``Int m
      if k + l == 0 then
        mkApp5 (mkConst ``Order.del) (enc k) (enc l) X (vecExpr v t) e
      else mkApp6 (mkConst ``Order.add) (enc k) (enc l) m X (vecExpr v t) e

/-- The proof term that a linear form equals its sorted version. -/
def sortProof (v : Vars) : Vec → Expr
  | [] => same (mkConst ``dotZ)
  | (x, k) :: r =>
    let t := sort r
    let g := addProof v x k t
    if r == t then g else
    mkApp7 (mkConst ``Order.ins) (enc k) v[x]!.expr (vecExpr v r) (vecExpr v t)
      (vecExpr v (add x k t)) (sortProof v r) g

/-- Sorts the literals of a raw clause and transports its proof accordingly. -/
def prepare (v : Vars) (raw : Array Lit) (proof : Expr) : Clause :=
  let lits := raw.map fun p => { p with vec := sort p.vec }
  ⟨lits, Thunk.mk fun _ =>
    if raw == lits then proof else
    let args := Array.ofFn fun i : Fin raw.size =>
      let p := raw[i]
      let l := lits[i.val]!.vec
      let m := mkBVar (raw.size - 1 - i.val)
      if p.vec == l then m else
      mkApp6 (mkConst ``Order.restore) (toExpr p.strict) (enc p.const) (vecExpr v p.vec)
        (vecExpr v l) (sortProof v p.vec) m
    bindMiss v true lits (mkAppN proof args), false⟩

/-- A solver variable key: a natural number expression and whether it stands for its logarithm or
its value. -/
structure Key where
  /-- The natural number expression underlying the solver variable. -/
  nat : Expr
  /-- Whether the key stands for the logarithm of `nat` rather than its value. -/
  log : Bool
  deriving BEq, Hashable, Inhabited

/-- The real expression `L n` or `V n` denoted by a key. -/
def Key.expr (k : Key) :=
  mkApp (mkConst (if k.log then ``L else ``V)) k.nat

/-- A literal over keys: strictness, a constant and a list of key coefficients. -/
structure RawLit where
  /-- Whether the inequality expressed by this literal over keys is strict. -/
  strict : Bool
  /-- The integer constant term of the literal over keys. -/
  const : Int
  /-- The list of keys paired with their integer coefficients. -/
  vec : List (Key × Int)

/-- A clause over keys together with its proof. -/
structure Raw where
  /-- The literals over keys that make up the clause. -/
  lits : Array RawLit
  /-- The proof expression of the clause. -/
  proof : Expr

/-- Converts a raw clause into a solver clause by replacing keys with variable indices. -/
def compile (v : Vars) (idx : Key → Nat) (r : Raw) : Clause :=
  let ls := r.lits.map fun p =>
    (⟨p.strict, p.const, p.vec.map fun (x, k) => (idx x, k)⟩ : Lit)
  prepare v ls r.proof

/-- The integer denoted by a numeral expression, allowing a negation and a cast from `Nat`. -/
def int? (e : Expr) : Option Int := do
  let neg := e.isAppOf ``Neg.neg
  let e := if neg then e.appArg! else e
  let e := if e.isAppOf ``Nat.cast then e.appArg! else e
  let i ← rawNum? e
  return if neg then -(i : Int) else i

/-- Splits an application of `dot` into its coefficient, variable and tail. -/
def dot? : Expr → Option (Int × Expr × Expr)
  | .app (.app (.app _ k) x) t => return (← int? k, x, t)
  | _ => none

/-- Parses a failed-literal type into a `RawLit` over `L` and `V` variables. -/
def lit? (h : Expr) : Option RawLit := do
  let .app (.app _ s) e := h | none
  let (c, _, t) ← dot? e
  let mut t := t
  let mut vec := []
  for _ in [:5] do
    if t.isConstOf ``dotZ then break
    let (k, .app f x, t') ← dot? t | none
    vec := ((⟨x, f.isConstOf ``L⟩ : Key), k) :: vec
    t := t'
  guard (t.isConstOf ``dotZ)
  return ⟨s.isConstOf ``true, c, vec.reverse⟩

/-- Parses a type of the form of a chain of literal hypotheses ending in `False` into a raw clause.
-/
def raw? (ty proof : Expr) : Option Raw := do
  let mut ty := ty
  let mut ls := #[]
  for _ in [:8] do
    let .forallE _ d b _ := ty | break
    ls := ls.push (← lit? d)
    ty := b
  guard (ty.isConstOf ``False)
  return ⟨ls, proof⟩

/-- Parses a conjunction of clause types into raw clauses with the corresponding projection proofs.
-/
def raws? (ty proof : Expr) : Option (Array Raw) := do
  let mut ty := ty
  let mut proof := proof
  let mut cs := #[]
  for _ in [:8] do
    let .app (.app _ a) b := ty | break
    cs := cs.push (← raw? a (.proj ``And 0 proof))
    ty := b
    proof := .proj ``And 1 proof
  return cs.push (← raw? ty proof)

/-- A clause template: a lemma name and the arguments to apply to it. -/
structure Tmpl where
  /-- The name of the lemma to be applied. -/
  name : Name
  /-- The argument expressions to which the lemma `name` is applied. -/
  args : Array Expr

/-- Instantiates a template lemma and parses its statement into raw clauses. -/
def templates (t : Tmpl) : MetaM (Array Raw) := do
  let mut ty := (← getConstInfo t.name).type
  for _ in t.args do ty := ty.bindingBody!
  ty := ty.instantiateRev t.args
  let proof := mkAppN (mkConst t.name) t.args
  let some cs := raws? ty proof | throwError "bad oom clause {t.name} : {ty}"
  return cs

end
end OAI.NumberTheory.HeckeWeil.Flats.Oom
