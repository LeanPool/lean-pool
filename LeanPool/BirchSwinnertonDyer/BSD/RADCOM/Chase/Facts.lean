/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import Lean.Expr

/-!
# Proof construction

All proofs are computed lazily (after solving), as a DAG of applications.
There is no mutation of this DAG, and it's a convenient representation during the
search itself.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase

open Lean

/-- Sheet parameter, common to all rules. -/
structure Ctx where
  /-- The expression for the sheet used by all rules. -/
  sheet : Expr
  deriving Inhabited

/-- A chase certificate constant applied to the sheet and the given arguments. -/
def Ctx.cert (c : Ctx) (n : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp (mkConst (`OAI.NumberTheory.BSD.RADCOM.Chase.Cert ++ n)) c.sheet) args

/-- The expression for an integer literal. -/
def intLit (k : Int) : Expr :=
  match k with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-! ## Sparse vectors -/

/-- A generator of the chase: a unique index and the element term it denotes. -/
structure Gen where
  /-- Unique ID within a run of the solver. -/
  idx : Nat
  /-- Elaborated term (e.g. a witness chosen by a decomposition rule). -/
  val : Expr
  deriving Inhabited

instance : BEq Gen := ⟨fun a b => a.idx == b.idx⟩

/-- Sparse vectors, represented in strictly decreasing generator order.
Cons caching the term keeps sharing in the proofs. -/
inductive Vec where
  | nil
  | cons (g : Gen) (coeff : Int) (tail : Vec) (term : Thunk Expr)
  deriving Inhabited

namespace Vec

instance : Zero Vec := ⟨.nil⟩

/-- Boolean equality of vectors, comparing generators and coefficients. -/
def eq : Vec → Vec → Bool
  | .nil, .nil => true
  | .cons g k t _, .cons g' k' t' _ => g == g' && k == k' && eq t t'
  | _, _ => false

instance : BEq Vec := ⟨eq⟩

/-- Whether a vector is the empty (zero) combination. -/
@[inline] def zero (x : Vec) : Bool := x matches .nil

/-- The element expression denoted by a vector. -/
def e (c : Ctx) : Vec → Expr
  | .nil => c.cert `zz
  | .cons _ _ _ t => t.get

/-- The vector consisting of the single generator `g` with coefficient `1`. -/
def atom (g : Gen) : Vec := .cons g 1 .nil (.pure g.val)

/-- Prepends the term `k` times `g` to a vector, omitting it if `k = 0`. -/
def push (c : Ctx) (g : Gen) (k : Int) (t : Vec) : Vec :=
  if k == 0 then t
  else if k == 1 && t.zero then atom g
  else
    .cons g k t (c.cert `cell #[t.e c, intLit k, g.val])

/-- Multiplies a vector by an integer scalar. -/
def scale (c : Ctx) (k : Int) : Vec → Vec
  | .nil => .nil
  | .cons g a t _ => push c g (k*a) (scale c k t)

/-- Bounded recursion implementing `axpy`; the first argument limits the depth. -/
def axpyAux (recursionLimit : Nat) (c : Ctx) (x : Vec) (k : Int) (y : Vec) : Vec :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    match y with
    | .nil => x
    | .cons h b u _ =>
    match x with
    | .nil => if k == 1 then y else scale c k y
    | .cons g a t _ =>
      if g.idx == h.idx then push c g (a + k*b) (axpyAux bound c t k u)
      else if g.idx > h.idx then push c g a (axpyAux bound c t k y)
      else push c h (k*b) (axpyAux bound c x k u)

/-- `x + k*y`. -/
def axpy (c : Ctx) (x : Vec) (k : Int) (y : Vec) : Vec :=
  axpyAux 1000000000 c x k y
/-- If `r = push c g k s`, drop that cell, returning `s`. -/
def uncons (r : Vec) (k : Int) : Vec :=
  if k == 0 then r
  else match r with
    | .nil => .nil
    | .cons _ _ s _ => s

/-- The proof certificate that a vector cell evaluates to `k` times `g` plus its tail. -/
def cellCert (c : Ctx) (g : Gen) (k : Int) (t : Vec) : Expr :=
  if k == 0 then c.cert `cell0 #[t.e c, g.val]
  else if k == 1 && t.zero then c.cert `cell1 #[g.val]
  else c.cert `cell_ok #[t.e c, intLit k, g.val]

/-- Bounded recursion implementing `mixCert`; the first argument limits the depth. -/
def mixCertAux (recursionLimit : Nat) (c : Ctx) (x : Vec) (k : Int) (y z : Vec) : Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if k == 0 then c.cert `cell0 #[x.e c, y.e c]
    else if k == -1 && z.zero then c.cert `mix_cancel #[x.e c]
    else if x.zero && k == 1 then c.cert `cell1 #[y.e c]
    else
      match y with
      | .nil => c.cert `mix_zero #[x.e c, intLit k]
      | .cons h b u _ => Id.run do
        let args := #[x.e c, intLit k, y.e c, z.e c]
        if let .cons g a t _ := x then
          if g.idx == h.idx then
            -- Removing the head (y is its generator with unit coefficient).
            if u.zero && b == 1 && a == -k then
              return c.cert `mix_pop #[t.e c, intLit k, x.e c, g.val, cellCert c g a t]
            let s := z.uncons (a+k*b)
            return c.cert `mix_pair (args ++ #[
              t.e c, u.e c, intLit a, intLit b, g.val, s.e c, cellCert c g a t,
              cellCert c h b u, mixCertAux bound c t k u s, cellCert c g (a+k*b) s])
          else if g.idx > h.idx then
            if t.zero && a == 1 && k == 1 then
              -- Prepending x (a generator) to y, which here is nonzero.
              return c.cert `mix_atom #[g.val, y.e c]
            let s := z.uncons a
            return c.cert `mix_left (args ++ #[
              t.e c, intLit a, g.val, s.e c, cellCert c g a t,
              mixCertAux bound c t k y s, cellCert c g a s])
        -- Prepending k times a generator to x.
        if u.zero && b == 1 then return cellCert c h k x
        let s := z.uncons (k*b)
        return c.cert `mix_right (args ++ #[
          u.e c, intLit b, h.val, s.e c, cellCert c h b u,
          mixCertAux bound c x k u s, cellCert c h (k*b) s])

/-- Construct proof of `Mix x k y z`, where `z = axpy x k y`. -/
def mixCert (c : Ctx) (x : Vec) (k : Int) (y z : Vec) : Expr :=
  mixCertAux 1000000000 c x k y z
/-- The leading coefficient of a vector, or `0` if it is empty. -/
@[inline] def lead : Vec → Int
  | .nil => 0
  | .cons _ k _ _ => k

/-- Whether all coefficients of a vector have absolute value below `2^160`. -/
def coeffOK : Vec → Bool
  | .nil => true
  | .cons _ a t _ => a.natAbs < 2^160 && coeffOK t

/-- Renders a vector as a formal sum of generators. -/
def fmt : Vec → String
  | .nil => "0"
  | .cons g k t _ =>
      let v := if k == 1 then s!"g{g.idx}" else s!"{k}*g{g.idx}"
      if t.zero then v else v ++ "+" ++ fmt t

end Vec

/-! ## Facts -/

/-- The predicates of chase facts: equation, subgroup membership, arrow graph, or a proof-free mark.
-/
inductive Pred where
  /-- An equivalence modulo known equations only. -/
  | eqn
  /-- Given subgroup contains the vector. -/
  | mem (subgroup : Expr)
  /-- Given arrow sends the vector to the second vector. -/
  | graph (arr : Expr)
  /-- Auxiliary span used as a hint (no proof). -/
  | mark
  deriving Inhabited

/-- Fact belonging to an implicit predicate. -/
structure Fact where
  /-- The input vector of the fact. -/
  x : Vec
  /-- Nonzero only for graphs. -/
  y : Vec
  /-- The lazily constructed proof of the fact. -/
  pf : Thunk Expr
  deriving Inhabited

namespace Fact

/-- Whether both vectors of a fact are zero. -/
@[inline] def zero (f : Fact) : Bool := f.x.zero && f.y.zero

/- In mark facts `pf` is never used. -/
/-- The hint fact for a vector, carrying no proof. -/
def mark (x : Vec) : Fact := ⟨x, 0, default⟩

/-- The zero fact of a predicate, with its certificate. -/
def zfact (c : Ctx) (p : Pred) : Fact :=
  ⟨0, 0, .mk fun _ => match p with
    | .eqn => c.cert `e0
    | .mem subgroup => c.cert `m0 #[subgroup]
    | .graph arr => c.cert `g0 #[arr]
    | .mark => default⟩

/-- The fact with zero second component obtained from an equation on the first vector. -/
def neutral (c : Ctx) (p : Pred) (e : Fact) : Fact :=
  ⟨e.x, 0, .mk fun _ => match p with
    | .eqn => e.pf.get
    | .mem subgroup => c.cert `m_eq #[subgroup, e.x.e c, e.pf.get]
    | .graph arr => c.cert `g_eq #[arr, e.x.e c, e.pf.get]
    | .mark => default⟩

/-- Combine facts; like `Vec.axpy`. -/
def mix (c : Ctx) (p : Pred) (a : Fact) (k : Int) (b : Fact) : Fact :=
  if b.zero then a
  else if k == 1 && a.zero then b
  else
    let x := Vec.axpy c a.x k b.x
    let y := Vec.axpy c a.y k b.y
    if x.zero && y.zero then zfact c p
    else
      ⟨x, y, .mk fun _ => match p with
        | .eqn => c.cert `e_mix #[
            a.x.e c, intLit k, b.x.e c, x.e c,
            Vec.mixCert c a.x k b.x x, a.pf.get, b.pf.get]
        | .mem subgroup => c.cert `m_mix #[
            subgroup, a.x.e c, intLit k, b.x.e c, x.e c,
            Vec.mixCert c a.x k b.x x, a.pf.get, b.pf.get]
        | .graph arr => c.cert `g_mix #[
            arr, a.x.e c, intLit k, b.x.e c, x.e c, a.y.e c, b.y.e c, y.e c,
            Vec.mixCert c a.x k b.x x, Vec.mixCert c a.y k b.y y, a.pf.get, b.pf.get]
        | .mark => default⟩

/-- Consequence of a graph fact with zero input. -/
def kernel (c : Ctx) (arr : Expr) (a : Fact) : Fact :=
  ⟨a.y, 0, c.cert `g_kernel #[arr, a.y.e c, a.pf.get]⟩

/-- Renders a fact, as a single vector or a pair. -/
def fmt (a : Fact) : String :=
  if a.y.zero then a.x.fmt else s!"({a.x.fmt} → {a.y.fmt})"

end Fact

end OAI.NumberTheory.BSD.RADCOM.Chase
