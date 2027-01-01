/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Basic

/-! # Core data for the tally tactic -/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

/-- To get templates for field operation expressions in one shot. -/
structure Kit (K : Type*) where
  /-- The addition operation on `K`. -/
  add : K → K → K
  /-- The subtraction operation on `K`. -/
  sub : K → K → K
  /-- The multiplication operation on `K`. -/
  mul : K → K → K
  /-- The division operation on `K`. -/
  div : K → K → K
  /-- The negation operation on `K`. -/
  neg : K → K
  /-- The inversion operation on `K`. -/
  inv : K → K
  /-- The zero element of `K`. -/
  zero : K
  /-- The unit element of `K`. -/
  one : K
  /-- The natural-number power operation on `K`. -/
  pow : K → Nat → K
  /-- A natural number serving as the template for the exponent two. -/
  two : Nat

/-- The kit of field operations `+`, `-`, `*`, `/`, negation, inverse, `0`, `1`, power and `2` on
`K`. -/
abbrev kit (K : Type*) [Field K] : Kit K :=
  ⟨HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv, Neg.neg, Inv.inv, 0, 1, HPow.hPow, 2⟩

meta section
open Lean Meta

/-- Bounded recursion implementing `head`; the first argument limits the depth. -/
def headAux (recursionLimit : Nat) (e : Expr) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => withIncRecDepth do
    let e := e.consumeMData
    match e.getAppFn with
    | .mdata _ f => headAux bound (mkAppN f e.getAppArgs)
    | .letE _ _ v b _ => headAux bound (mkAppN (b.instantiate1 v) e.getAppArgs)
    | .lam .. => if e.isApp then headAux bound e.headBeta else return e
    | _ => return e

/-- Just head beta and syntactic lets, not zeta-delta. -/
def head (e : Expr) : MetaM Expr :=
  headAux 1000000000 e
/-- The expression for the dependent arrow type from `d` to `b`. -/
def arr (d b : Expr) : Expr := mkForall `x .default d b

/-- The lambda expression binding a variable of type `d` over the body `b`. -/
def fn (d b : Expr) : Expr := mkLambda `i .default d b

/-- Tests whether two expressions are definitionally equal, using reducible transparency. -/
def same (x y : Expr) : MetaM Bool := do
  if x == y then return true
  withNewMCtxDepth <| withReducibleAndInstances do
    isDefEq x y <&&> processPostponed false

/-- The tally engine expects fully elaborated expressions (in particular
no expression metavariables; universe metavariables OK). -/
def settled (e : Expr) : MetaM Expr := do
  if !e.hasExprMVar then return e
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "tally: unexpected metavariable(s) in{indentExpr e}"
  return e

/-- Tests whether the inferred type of `e` is `ty`. -/
def hasType (e ty : Expr) : MetaM Bool := do
  same (← inferType e) ty

/-- Unfold a projection function and reduce the resulting projection, if possible. -/
def exposeProj (e : Expr) : MetaM Expr := do
  let some p ← delta? e | return e
  let some v ← withTransparency .default <| reduceProj? p | return e
  instantiateMVars v

/-- The four binary field operations: addition, subtraction, multiplication and division. -/
inductive Bin | add | sub | mul | div
  deriving BEq, Inhabited

/-- The scalar field data of a tally: its universe level, type, instance and the expressions for
each field operation and constant. -/
structure Scalars where
  /-- The universe level of the scalar type. -/
  u : Level
  /-- The expression for the scalar field type. -/
  K : Expr
  /-- The expression for the instance on the scalar type. -/
  inst : Expr
  /-- The expression for addition on the scalars. -/
  add : Expr
  /-- The expression for subtraction on the scalars. -/
  sub : Expr
  /-- The expression for multiplication on the scalars. -/
  mul : Expr
  /-- The expression for division on the scalars. -/
  div : Expr
  /-- The expression for negation on the scalars. -/
  neg : Expr
  /-- The expression for inversion on the scalars. -/
  inv : Expr
  /-- The expression for the scalar zero. -/
  zero : Expr
  /-- The expression for the scalar one. -/
  one : Expr
  /-- The expression for the power operation on the scalars. -/
  pow : Expr
  /-- The expression for the numeral two. -/
  two : Expr
  deriving Inhabited

/-- Loads the scalar data of a field `K` from its tally kit. -/
def Scalars.load (K : Expr) : MetaM Scalars := do
  let K ← settled K
  let u ← getDecLevel K
  let inst ← settled (← synthInstance <| mkApp (mkConst ``Field [u]) K)
  let all ← whnf <| mkApp2 (mkConst ``kit [u]) K inst
  unless all.isAppOfArity ``Kit.mk 11 do throwError "expected tally kit"
  let a := all.getAppArgs
  return ⟨u, K, inst, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!⟩

/-- The expression for the given binary operation on the scalars. -/
def Scalars.bin (s : Scalars) : Bin → Expr
  | .add => s.add
  | .sub => s.sub
  | .mul => s.mul
  | .div => s.div

/-- The expression for the type `K → K → Prop` of relations on the scalars. -/
def Scalars.relType (s : Scalars) : Expr := arr s.K (arr s.K (mkSort 0))

/-- The equality relation on the scalar field as an expression. -/
def Scalars.eq (s : Scalars) : Expr :=
  mkApp (mkConst ``Eq [s.u.succ]) s.K

/-- The proof of reflexivity `x = x` on the scalar field. -/
def Scalars.refl (s : Scalars) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [s.u.succ]) s.K x

/-- Tests whether an expression is the numeral `n`. -/
def numeral (e : Expr) (n : Nat) : Bool :=
  match e.consumeMData with
  | .lit (.natVal k) => k == n
  | v =>
    v.isAppOfArity ``OfNat.ofNat 3 && (v.getArg! 1).rawNatLit? == some n

/-- Tests whether an expression is the zero of the scalar field. -/
def isZero (s : Scalars) (e : Expr) : MetaM Bool := do
  unless numeral e 0 || e.isAppOf ``Zero.zero do return false
  same e s.zero

/-- Tests whether an expression is the one of the scalar field. -/
def isOne (s : Scalars) (e : Expr) : MetaM Bool := do
  unless numeral e 1 || e.isAppOf ``One.one do return false
  same e s.one

/-- The data of a summation operator: scalars, index type, operator, instances for validity and
mass, and a flag for probability. -/
structure Op where
  /-- The scalar field data over which the operator sums. -/
  s : Scalars
  /-- The expression for the index type. -/
  i : Expr
  /-- The universe level of the index type. -/
  v : Level
  /-- The expression for the summation operator. -/
  op : Expr
  /-- The expression for the operator's instance. -/
  inst : Expr
  /-- The expression for the validity predicate of the operator. -/
  valid : Expr
  /-- The expression for the mass of the operator. -/
  mass : Expr
  /-- The expression used to display the operator. -/
  display : Expr
  /-- The flag indicating whether the operator is a probability. -/
  isProb : Bool
  deriving Inhabited

/-- The application of the named lemma to the operator's parameters and the extra arguments `xs`. -/
def Op.form (t : Op) (n : Name) (xs : Array Expr := #[]) : Expr :=
  mkAppN (mkAppN (mkConst n [t.s.u, t.v]) #[t.s.K, t.s.inst, t.i, t.op, t.inst]) xs

/-- Rewrite `start = stop` (always in `K` except `atomRelation` in Prop). -/
structure Rewrite where
  /-- The left-hand expression of the rewrite. -/
  start : Expr
  /-- The right-hand expression of the rewrite. -/
  stop : Expr
  /-- None for definitional equality. -/
  pf? : Option Expr
  deriving Inhabited

/-- The trivial rewrite of an expression to itself without a proof. -/
def Rewrite.rfl (e : Expr) : Rewrite := ⟨e,e,none⟩

/-- The proof of a rewrite, which is `refl` when none is stored. -/
def Rewrite.proof (w : Rewrite) (s : Scalars) : Expr :=
  w.pf?.getD (s.refl w.start)

/-- Certificate pairing family and value. -/
structure Cert where
  /-- body of family, bound variable 0 for index -/
  body : Expr
  /-- The expression for the value that the family sums to. -/
  val : Expr
  /-- Proof of `Sums`. -/
  pf : Expr
  deriving Inhabited

/-- The function from the index to the certificate body. -/
def Cert.family (c : Cert) (t : Op) : Expr := fn t.i c.body

/-- Arithmetic operation that matches our field instance at instances transparency. -/
inductive Arith
  | bin (k : Bin) (x y : Expr)
  | neg (x : Expr)
  | square (x : Expr)
  | other
  deriving Inhabited

/-- Shared config for tally tactics; some fields specific to one tactic. -/
structure Config where
  /-- `focus_sum`: use `Ascend.Along` rather than `∀`. -/
  ae : Bool := false
  /-- Focus: use the second variant of `Ascend.Along`. -/
  full : Bool := false
  /-- Focus: when pulling a sum at a product, try right operand before left. -/
  right : Bool := false
  /-- Focus: pull through other registered sums via `Exchange`. -/
  swap : Bool := false
  /-- Focus: if a constant can't otherwise be pulled, divide by mass
  (requires nonzero mass). -/
  normalize : Bool := false
  /-- Assume probability (mass one) for all pulled/pushed sums. If relying
  on this, and mass isn't recognized as one, generates side goal. -/
  prob : Bool := false
  /-- Atomize: distribute products of nonconstants inside sums.
  Also turns division by nonconstants into multiplication by inverse. -/
  expand : Bool := true
  /-- Atomize (requires `expand`): sort factors of monomials. -/
  sort : Bool := true
  /-- Atomize (requires `expand`): expand nonconstant square as product. -/
  square : Bool := false
  /-- Atomize: also process sums inside other sums. -/
  nested : Bool := true
  /-- Return nontrivial side goals instead of attempting to solve them. -/
  side : Bool := false
  deriving Inhabited

/-- The elaboration context of the tally: configuration, scalars, outer local context and instances,
the scope and the last introduced variable. -/
structure Context where
  /-- The configuration of the tally. -/
  cfg : Config
  /-- The scalar field data in use. -/
  s : Scalars
  /-- The local context outside the tally's scope. -/
  outer : LocalContext
  /-- The local instances of the outer context. -/
  insts : LocalInstances
  /-- The array of expressions for the variables in the current scope. -/
  scope : Array Expr := #[]
  /-- Last introduced fvar identifies a scope (or none at root). -/
  key : Option FVarId := none

/-- A cache keyed by the current scope variable and an expression key. -/
abbrev Cache (α β : Type) [BEq α] [Hashable α] :=
  PersistentHashMap (Option FVarId × α) β

/-- The mutable state of the tally, a collection of caches. -/
structure State where
  /-- The cache of scalar field data looked up for each expression. -/
  fields : Cache Expr (Option Scalars) := {}
  /-- The cache of operator data keyed by a pair of expressions. -/
  ops : Cache (Expr × Expr) (Option Op) := {}
  /-- The cache of arithmetic data for each expression. -/
  arith : Cache Expr Arith := {}
  /-- The cache of discovered operators for each expression. -/
  discover : Cache Expr (Option Op) := {}
  /-- The cache of certificates from `seek` for expression pairs. -/
  seek : Cache (Expr × Expr) (Option Cert) := {}
  /-- The cache of certificates from `force` for expression pairs. -/
  force : Cache (Expr × Expr) (Option Cert) := {}
  /-- The cache of atom rewrites for each expression. -/
  atom : Cache Expr Rewrite := {}
  /-- The cache of ordering comparisons between pairs of expressions. -/
  compare : Cache (Expr × Expr) Ordering := {}
  /-- The cache of normalization rewrites for each expression. -/
  norm : Cache Expr Rewrite := {}
  /-- The cache of product rewrites for pairs of expressions. -/
  product : Cache (Expr × Expr) Rewrite := {}
  /-- The cache of linearity certificates for each expression. -/
  linear : Cache Expr (Option Cert) := {}
  /-- The persistent map from side condition expressions to associated expressions. -/
  sides : PersistentHashMap Expr Expr := {}
  /-- The array of metavariables for outstanding proof obligations. -/
  obligations : Array MVarId := #[]
  deriving Inhabited

/-- The tally monad: a reader of the context over a state over `MetaM`. -/
abbrev M := ReaderT Context <| StateT State MetaM

/-- The current configuration. -/
def cfg : M Config := do return (← read).cfg
/-- The scalar data of the context. -/
def scalars : M Scalars := do return (← read).s

/-- Runs a tally computation, returning its result and the pending obligations. -/
def run {α : Type} (s : Scalars) (cfg : Config) (k : M α) :
    MetaM (α × Array MVarId) := do
  let (a, st) ← k { s, cfg, outer := ← getLCtx, insts := ← getLocalInstances } {}
  return (a, st.obligations)

/-- Runs a computation under a fresh index variable of type `ty` added to the scope. -/
def scopedVar {α : Type} (ty : Expr) (k : Expr → M α) : M α :=
  withLocalDeclD `i ty fun x =>
    withReader (fun c => { c with scope := c.scope.push x, key := some x.fvarId! }) do
      -- Don't let the freshly introduced symbol affect instance synthesis.
      withLCtx (← getLCtx) (← read).insts (k x)

/-- Runs a computation after incrementing the recursion depth and checking system limits. -/
def descend {α : Type} (k : M α) : M α := fun ctx st =>
  withIncRecDepth do
    Core.checkSystem "tally"
    k ctx st

/-- Memoizes the computation `k` in the cache at the current scope and the given key. -/
def memo {α β : Type} [BEq α] [Hashable α]
    (cache : State → Cache α β)
    (setCache : State → Cache α β → State)
    (key : α) (k : M β) : M β := do
  let key := ((← read).key, key)
  if let some v := (cache (← get)).find? key then
    return v
  let v ← descend k
  modify fun st => setCache st ((cache st).insert key v)
  return v

/-- New side goal in the outer context. If under (engine-introduced)
binders, abstract used variables. Solves `True` immediately. -/
def need (type : Expr) : M Expr := do
  let type ← head (← settled type)
  if type.isConstOf ``True then return mkConst ``True.intro
  let c ← read
  let mut goal := type
  let mut args := #[]
  for x in c.scope.reverse do
    if goal.containsFVar x.fvarId! then
      goal := arr (← inferType x) (goal.abstract #[x])
      args := args.push x
  let pf ← match (← get).sides.find? goal with
    | some pf => pure pf
    | none =>
      let m ← withLCtx c.outer c.insts <| mkFreshExprSyntheticOpaqueMVar goal
      modify fun st => { st with
        sides := st.sides.insert goal m
        obligations := st.obligations.push m.mvarId! }
      pure m
  return mkAppN pf args.reverse

/-- Operator type for index `i`. -/
def opType (K i : Expr) : Expr := arr (arr i K) K

/-- If `op` has the right shape and there's a `Summator` instance, retrieve it
and project out its data fields (when possible leaving the raw expressions
as defined by the instance).
-/
def loadOp? (op : Expr) : M (Option Op) := do
  let s ← scalars
  memo State.ops (fun st v => { st with ops := v }) (s.K,op) do
    let .forallE _ dom .. ← withReducibleAndInstances <| whnf (← inferType op) | return none
    let .forallE _ i .. ← withReducibleAndInstances <| whnf dom | return none
    unless ← hasType op (opType s.K i) do return none
    let i ← settled i
    let v ← getLevel i
    let base n := mkAppN (mkConst n [s.u,v]) #[s.K,s.inst,i,op]
    let .some inst ← trySynthInstance (base ``Summator) | return none
    let inst ← settled inst
    let valid ← settled (← exposeProj (mkApp (base ``Summator.Valid) inst))
    let hole ← mkFreshExprMVar s.K
    let (mass, display) ←
      match ← trySynthInstance (mkApp2 (base ``Display) inst hole) with
      | .some d => pure (← settled hole, ← settled d)
      | _ =>
        pure (← settled (← exposeProj (mkApp (base ``Summator.mass) inst)),
          mkApp (base ``display_std) inst)
    let isProb ← isOne s (← head mass)
    return some { s, i, v, op, inst, valid, mass, display, isProb }

/-- Loads the tally operator data for `op`, throwing an error if it is not a tally operator. -/
def loadOp (op : Expr) : M Op := do
  let op ← settled op
  let some t ← loadOp? op
    | throwError "not a tally operator (check type and Summator instance):{indentExpr op}"
  return t

/-- The binary operation named by `n`, if any. -/
def binName? (n : Name) : Option Bin :=
  if n == ``HAdd.hAdd || n == ``Add.add then some .add
  else if n == ``HSub.hSub || n == ``Sub.sub then some .sub
  else if n == ``HMul.hMul || n == ``Mul.mul then some .mul
  else if n == ``HDiv.hDiv || n == ``Div.div then some .div
  else none

/-- Detect supported arithmetic operations. -/
def arith (e : Expr) : M Arith :=
  memo State.arith (fun st v => { st with arith := v }) e do
    let s ← scalars
    let .app f y := e | return .other
    let some n := f.getAppFn.constName? | return .other
    if n == ``Neg.neg then
      if ← hasType f (arr s.K s.K) then
        if ← same f s.neg then return .neg y
      return .other
    let .app g x := f | return .other
    if let some b := binName? n then
      if ← hasType g (arr s.K (arr s.K s.K)) then
        if ← same g (s.bin b) then return .bin b x y
    else if (← cfg).square && (n == ``HPow.hPow || n == ``Pow.pow) then
      if ← hasType g (arr s.K (arr (mkConst ``Nat) s.K)) then
        if numeral y 2 then
          if ← same g s.pow then
            if ← same y s.two then return .square x
    return .other

namespace Op

/-- The application of the operator to the function with body `body`. -/
def apply (t : Op) (body : Expr) : Expr :=
  mkApp t.op (fn t.i body)

/-- The certificate that the sum of a body is itself, given its validity. -/
def selfCert (t : Op) (body : Expr) : M Cert := do
  let f := fn t.i body
  let h ← need (mkApp t.valid f)
  return ⟨body, t.apply body, t.form ``Sums.self #[f,h]⟩

/-- The certificate that the sum of zero is zero. -/
def zero (t : Op) : Cert :=
  ⟨t.s.zero, t.s.zero, t.form ``Sums.zero⟩

/-- The certificate that the sum of a constant `x` is mass times `x`. -/
def constantValue (t : Op) (x : Expr) : Cert :=
  ⟨x, mkApp2 t.s.mul t.mass x, t.form ``Display.constantValue #[t.mass,t.display,x]⟩

/-- The certificate that the sum of `1` is the mass. -/
def massCert (t : Op) : Cert :=
  ⟨t.s.one, t.mass, t.form ``Display.one #[t.mass,t.display]⟩

/-- Tests whether the operator is a probability or the configuration is set to probability. -/
def useProb (t : Op) : M Bool := do
  return t.isProb || (← cfg).prob

/-- The certificate for the sum of a constant under a probability operator. -/
def prob (t : Op) (x : Expr) : M Cert := do
  let h ←
    if t.isProb then pure (t.s.refl t.mass)
    else need (mkApp2 t.s.eq t.mass t.s.one)
  return ⟨x, x, t.form ``Display.probability #[t.mass,t.display,x,h]⟩

/-- The certificate that the normalized sum `x / mass` equals `x`. -/
def normalized (t : Op) (x : Expr) : M Cert := do
  let h ← need (mkApp3 (mkConst ``Ne [t.s.u.succ]) t.s.K t.mass t.s.zero)
  return ⟨mkApp2 t.s.div x t.mass, x, t.form ``Display.normalized #[t.mass,t.display,x,h]⟩

/-- The certificate for the negation of a sum. -/
def neg (t : Op) (a : Cert) : Cert :=
  ⟨mkApp t.s.neg a.body, mkApp t.s.neg a.val,
    t.form ``Sums.neg #[a.family t,a.val,a.pf]⟩

/-- The certificate for the sum or difference of two certified sums. -/
def plus (t : Op) (sub : Bool) (a b : Cert) : Cert :=
  let (op, rule) := if sub then (t.s.sub, ``Sums.sub) else (t.s.add, ``Sums.add)
  ⟨mkApp2 op a.body b.body, mkApp2 op a.val b.val,
    t.form rule #[a.family t,a.val,b.family t,b.val,a.pf,b.pf]⟩

/-- The certificate for the left scalar multiple of a certified sum. -/
def mulLeft (t : Op) (c : Expr) (a : Cert) : Cert :=
  ⟨mkApp2 t.s.mul c a.body, mkApp2 t.s.mul c a.val,
    t.form ``Sums.mul_left #[c,a.family t,a.val,a.pf]⟩

/-- The certificate for the right scalar multiple of a certified sum. -/
def mulRight (t : Op) (c : Expr) (a : Cert) : Cert :=
  ⟨mkApp2 t.s.mul a.body c, mkApp2 t.s.mul a.val c,
    t.form ``Sums.mul_right #[c,a.family t,a.val,a.pf]⟩

/-- The certificate for the division of a certified sum by a constant. -/
def div (t : Op) (c : Expr) (a : Cert) : Cert :=
  ⟨mkApp2 t.s.div a.body c, mkApp2 t.s.div a.val c,
    t.form ``Sums.div #[c,a.family t,a.val,a.pf]⟩

/-- The rewrite from the operator applied to a body to its certified value. -/
def eq (t : Op) (a : Cert) : Rewrite :=
  ⟨t.apply a.body, a.val, some (t.form ``Sums.eq #[a.family t,a.val,a.pf])⟩

end Op

end
end OAI.NumberTheory.RankCircuits.Tally.Engine
