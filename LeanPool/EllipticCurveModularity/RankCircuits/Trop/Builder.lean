/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Trop.MagCert
public meta import Lean.Meta.Basic

/-!
Proof term builder common to conflict certificates.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

/-- The universe level, field type and solver kit used to build proof terms. -/
structure FieldCtx where
  /-- The universe level of the field type. -/
  u : Level
  /-- The expression for the field type. -/
  type : Expr
  /-- The expression for the bundled field kit. -/
  kit : Expr
deriving Inhabited

/-- The field context built from a type and its field, order and strictness instances. -/
def FieldCtx.mkKit (u : Level) (type field order strict : Expr) : FieldCtx :=
  { u, type, kit := mkApp4 (mkConst ``Kit.mk [u]) type field order strict }

/-- The named constant applied to the field kit. -/
def FieldCtx.fn (f : FieldCtx) (name : Name) : Expr :=
  mkApp (mkConst name [f.u]) f.kit

/-- The reflexivity proof of `x = x` in the field type. -/
def FieldCtx.rfl (f : FieldCtx) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [mkLevelSucc f.u]) f.type x

/-- The Lean expression for a Boolean value. -/
def atomBool (v : Bool) : Expr :=
  if v then mkConst ``Bool.true else mkConst ``Bool.false

/-- Lambda with closed domain types, no dependencies. -/
def lam (types : Array Expr) (body : Expr) : Expr :=
  types.foldr (fun ty e => mkLambda `h .default ty e) body

namespace Builder

/-- The builder context: a field context with placeholders for the packing base and variable
environment. -/
structure Context extends FieldCtx where
  /-- Placeholders for the packing base and variable environment bundle. -/
  q : Expr
  /-- The placeholder expression for the basis of packing base and environment. -/
  basis : Expr

/-- The builder state: indices of variables, their list and the largest certificate mass seen. -/
structure State where
  /-- The index assigned to each variable expression. -/
  coords : Std.HashMap Expr Nat := {}
  /-- The variable expressions in index order. -/
  vars : Array Expr := #[]
  /-- The largest code mass seen so far. -/
  mass : Nat := 1

end Builder

/-- The monad for building certificate proof terms. -/
abbrev Builder := ReaderT Builder.Context (StateRefT Builder.State CoreM)

namespace Builder

/-- Bounded recursion implementing `env`; the first argument limits the depth. -/
private def envAux (recursionLimit : Nat) (f : FieldCtx) (xs : Array Expr) (lo hi : Nat) : Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      mkApp3 (f.fn ``fork) (mkRawNatLit (mid-1)) (envAux bound f xs lo mid)
          (envAux bound f xs mid hi)
    else
      lam #[mkConst ``Nat] xs[lo]!

private def env (f : FieldCtx) (xs : Array Expr) (lo hi : Nat) : Expr :=
  envAux 1000000000 f xs lo hi
/-- Runs a proof builder and instantiates the placeholder base and environment with the collected
variables. -/
def run (f : FieldCtx) (go : Builder Expr) : CoreM Expr := do
  let q := mkFVar (← mkFreshFVarId)
  let b := mkFVar (← mkFreshFVarId)
  let (p,s) ← (go { toFieldCtx := f, q := q, basis := b }).run {}
  if s.vars.isEmpty then
    if p.containsFVar b.fvarId! || p.containsFVar q.fvarId! then
      throwError "trop: missing packing variables"
    return p
  -- Keep reduction and certificate size reasonable.
  if s.vars.size > 100000 || s.vars.size * ((s.mass+1).log2 + 1) > 500000 then
    throwError "trop: would need very large packing codes"
  let base := mkRawNatLit (s.mass+1)
  let basis := mkApp2 (f.fn ``Basis.mk) base (env f s.vars 0 s.vars.size)
  return p.replaceFVars #[q,b] #[base,basis]

/-- The named constant applied to the field kit and the basis. -/
def Context.withBasis (c : Context) (name : Name) : Expr :=
  mkApp (c.fn name) c.basis

/-- The reflexivity proof for the packing base placeholder. -/
def Context.qProof (c : Context) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) c.q

end Builder

/-- A packed code expression together with its mass bound. -/
structure Code where
  /-- The expression for the packed code. -/
  e : Expr
  /-- The mass of the code. -/
  mass : Nat
deriving Inhabited

namespace Code

/-- The code expression of the zero combination. -/
def zero : Code := ⟨mkConst ``Pack.zero, 0⟩
/-- The sum of two codes, adding their masses. -/
def plus (x y : Code) : Code := ⟨mkApp2 (mkConst ``Pack.plus) x.e y.e, x.mass+y.mass⟩
/-- The negated code, swapping positive and negative parts. -/
def swap (x : Code) : Code := ⟨mkApp (mkConst ``Pack.swap) x.e, x.mass⟩
/-- The code multiplied by the natural number `n`. -/
def times (x : Code) (n : Nat) : Code :=
  ⟨mkApp2 (mkConst ``Pack.times) x.e (mkRawNatLit n), n*x.mass⟩
/-- The code `x`, negated when `minus` is true. -/
def signed (x : Code) (minus : Bool) : Code := if minus then x.swap else x

-- Caller has verified coefficient balance.
/-- The proof that a balanced code passes the `checked` test, updating the maximal mass. -/
def check (x : Code) : Builder Expr := do
  modify fun s => { s with mass := max s.mass x.mass }
  let c ← read
  let h := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (atomBool true)
  return mkApp4 (c.withBasis ``checked) x.e c.q c.qProof h

end Code

/-- A packed code together with a proof about it. -/
structure Cert where
  /-- The packed code of the certificate. -/
  code : Code
  /-- The proof term attached to the code. -/
  proof : Expr
deriving Inhabited

/-- Applies a function expression to the code and proof of a certificate. -/
def Cert.args (x : Cert) (fn : Expr) : Expr := mkApp2 fn x.code.e x.proof

/-- The sum of two certificates using the combining theorem `thm`. -/
def Cert.plus (thm : Expr) (x y : Cert) : Cert :=
  ⟨x.code.plus y.code, y.args (x.args thm)⟩

/-- The negation of a certificate using the theorem `thm`. -/
def Cert.neg (thm : Expr) (x : Cert) : Cert :=
  ⟨x.code.swap, x.args thm⟩

/-- The `n`-fold multiple of a certificate, unchanged when `n = 1`. -/
def Cert.times (thm : Expr) (x : Cert) (n : Nat) : Cert :=
  if n == 1 then x
  else ⟨x.code.times n, mkApp (x.args thm) (mkRawNatLit n)⟩

/-- The balanced sum of an array of certificates, or `none` if it is empty. -/
def Cert.fold? (thm : Expr) (xs : Array Cert) : Option Cert :=
  if xs.isEmpty then none else some (go 0 xs.size)
where
  go (lo hi : Nat) : Cert :=
    if lo+1 < hi then
      let mid := (lo+hi)/2
      Cert.plus thm (go lo mid) (go mid hi)
    else xs[lo]!
  termination_by hi - lo
  decreasing_by all_goals omega

/-- A certificate together with the variable expression it locates. -/
structure Place extends Cert where
  /-- The variable expression. -/
  x : Expr

/-- Applies `fn` to the variable and then to the certificate of the place. -/
def Place.useAt (p : Place) (fn : Expr) : Expr := p.toCert.args (mkApp fn p.x)

/-- Finds or assigns the index of a variable and returns its spot certificate. -/
def locate (x : Expr) : Builder Place := do
  let i ← modifyGet fun s =>
    if let some i := s.coords[x]? then (i,s) else
    let i := s.vars.size
    (i, { s with coords := s.coords.insert x i, vars := s.vars.push x })
  let i := mkRawNatLit i
  let c ← read
  let w := mkApp2 (mkConst ``Nat.pow) c.q i
  return {
    x, code := ⟨mkApp (mkConst ``Pack.spot) w, 1⟩
    proof := mkApp5 (c.withBasis ``spot_intro) i x c.q (c.toFieldCtx.rfl x) c.qProof }

end OAI.NumberTheory.RankCircuits.Tropic
