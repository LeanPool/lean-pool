/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Money.Translate

/-!
# Parsing and extensions

This stage receives proof terms (for refutation), extracting a `Problem`.
`prop` parses propositions to find comparisons. `parse` moves both sides
of comparisons into the real term DAG via proof-producing reductions.
Some operations are translated by a rewrite and reparsing the RHS.
Unknown heads: treat as atoms; the sharing heuristic groups by head
and tries definitional equality.

See `Money.lean` for assumptions on inputs (including `money_add`
attributes) and limitations.
-/

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money
open Lean Meta Qq

/-- Parsing options. -/
structure ParseConfig where
  /-- Unfold local context let-declarations at the head when parsing. -/
  zeta : Bool := true
  /-- Compare atoms by definitional equality (within a head symbol). -/
  defeq : Bool := true
  /-- Transparency for atom comparison. -/
  transparency : TransparencyMode := .reducible
  /-- Use unit-gap rules near zero at integer terms. -/
  units : Bool := true
  /-- Try to infer nonnegativity of norm/distance atoms. -/
  norms : Bool := true
  /-- Enable `money_add` triggers. -/
  triggers : Bool := true
  /-- Unfold reducible constants at unknown heads. -/
  unfoldReducible : Bool := false
  deriving Inhabited

/-- The number domains handled by parsing: real, natural and integer. -/
inductive Domain where | real | nat | int
  deriving Inhabited, BEq

/-- A source-language expression with its domain and the index of its real term. -/
structure Source where
  /-- The domain of the source-language expression. -/
  domain : Domain
  /-- Source-language expression. -/
  expr : Expr
  /-- ID of normalized interned real term. -/
  id : Nat
  deriving Inhabited

/-- A hook runs once, after parsing inputs, and can supply additional proofs.
Sources include subterms of arithmetic expressions and terms obtained while
processing (including before and after unfolding).

Hooks should be deterministic. As with lemma inputs, returned proofs must be
well-typed. They should be metavariable-free. -/
abbrev Hook := Array Source → MetaM (Array Expr)

/-- User extensions of the parser: names to unfold and extra lemmas indexed by head name. -/
structure Ext where
  /-- The set of names to unfold while parsing. -/
  unfold : NameSet := {}
  /-- The extra lemma names, indexed by head name. -/
  add : NameMap (List Name) := {}
  deriving Inhabited

/-- The environment extension storing the names to unfold and extra lemmas registered for the
`money` parser. -/
initialize extension : SimpleScopedEnvExtension (Name × Option Name) Ext ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (k, v) =>
      if let some n := v then { s with add := s.add.insert k (n :: s.add.getD k []) }
      else { s with unfold := s.unfold.insert k }
  }

/-- `@[money_add f]` on a lemma makes `money` instantiate it whenever it parses `f`. -/
syntax (name := moneyAdd) "money_add " ident : attr

initialize registerBuiltinAttribute {
  name := `money_unfold
  descr := "unfold in money arithmetic parsing"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    extension.add (decl, none) kind
}

initialize registerBuiltinAttribute {
  name := `moneyAdd
  descr := "at applications of a symbol in money, supply a lemma applied to the same arguments"
  add := fun decl stx kind => do
    let k ← Elab.realizeGlobalConstNoOverloadWithInfo stx[1]
    extension.add (k, some decl) kind
}

/-- Input comparison; rel = none denotes disequality. -/
structure Input where
  /-- The term index of the left-hand side of the comparison. -/
  x : Nat
  /-- The term index of the right-hand side of the comparison. -/
  y : Nat
  /-- The relation of the comparison, with `none` denoting disequality. -/
  rel : Option Rel
  /-- The proof of the input comparison. -/
  pf : Expr
  /-- Optionally, strengthen strict to unit gap (proof of x < y → x+1 ≤ y). -/
  gap? : Option Expr := none
  /-- An optional proof of the unit-gap strengthening in the reverse direction. -/
  gapRev? : Option Expr := none
  /-- Priority hint: goal/explicit sources. -/
  focus : Bool := false
  deriving Inhabited

/-- Parsed problem, for refutation. -/
structure Problem where
  /-- The term graph of the parsed problem. -/
  arena : Arena := Arena.init
  /-- The parsed input comparisons. -/
  inputs : Array Input := #[]
  /-- Whole-number tags (proofs of `Translate.Whole`). -/
  whole : Std.HashMap Nat Expr := {}
  deriving Inhabited

namespace Parser

/-- Parser configuration with the extensions and a flag marking focus facts. -/
structure Reader extends ParseConfig where
  /-- The user extensions applied by the parser. -/
  ext : Ext
  /-- Whether the facts being read are marked as focus facts. -/
  focus : Bool := false

/-- Parser state: the problem being built, reduction cache, source atoms, pending proofs and seen
set. -/
structure State extends Problem where
  /-- The cache of reductions of expressions. -/
  cache : Std.HashMap Expr Reduction := {}
  /-- The array of source atoms encountered. -/
  sources : Array Source := #[]
  /-- Group source atoms by head. -/
  atoms : Std.HashMap Expr (List (Domain × Expr × Term)) := {}
  /-- New proofs via `money_add` waiting for propagation back through parser. -/
  agenda : Array Expr := #[]
  /-- The set of expression and Boolean pairs already seen. -/
  seen : Std.HashSet (Expr × Bool) := {}

/-- The parsing monad. -/
abbrev P := ReaderT Reader (StateRefT State MetaM)

/-- Runs an arena-building action inside the parsing monad. -/
@[inline] def build {α} (b : Build α) : P α :=
  modifyGet fun s =>
    let (a, arena) := b s.arena
    (a, { s with arena })

/-- The real expression of `e`, casting from `ℕ` or `ℤ` if needed. -/
def liftE (d : Domain) (e : Expr) : Expr :=
  match d with
  | .real => e
  | .nat => mkApp q(Nat.cast : ℕ → ℝ) e
  | .int => mkApp q(Int.cast : ℤ → ℝ) e

/-- Records sign information for a term that is a norm or a distance. -/
def normSign (t : Term) : P Unit := do
  let .const f us := t.e.getAppFn | return
  let norm := f == ``Norm.norm
  unless (norm && t.e.getAppNumArgs == 3) ||
      (f == ``Dist.dist && t.e.getAppNumArgs == 4) do return
  let args := t.e.getAppArgs
  let cls := mkConst (if norm then ``SeminormedAddGroup else ``PseudoMetricSpace) us
  let .some inst ← trySynthInstance (mkApp cls args[0]!) | return
  let name := if norm then ``norm_nonneg else ``dist_nonneg
  let pf := mkAppN (mkConst name us) (args.set! 1 inst)
  let rhs := (← inferType pf).appArg!
  if ← withTransparency .instances (isDefEq t.e rhs) then
    modify fun s => { s with inputs := s.inputs.push { x := 0, y := t.id, rel := some .le, pf } }

/-- The term for an opaque expression, reusing a definitionally equal atom when configured. -/
def atom (d : Domain) (e : Expr) : P Reduction := do
  -- Ignore level spelling for head buckets.
  let key := match e.getAppFn with
    | .const n _ => mkConst n
    | f => f
  let cfg ← read
  let before := (← get).arena.terms.size
  let r : Term ← if cfg.defeq then do
    let ts := (← get).atoms.getD key []
    let reuse ← withTransparency cfg.transparency do
      ts.findM? fun (d', e', _) => do
        return d == d' && (← isDefEq e e')
    if let some (_, _, t) := reuse then pure t
    else
      let t ← build (Build.mk (.atom (liftE d e)))
      modify fun s => { s with atoms := s.atoms.insert key ((d, e, t) :: ts) }
      pure t
  else build (Build.mk (.atom (liftE d e)))
  if r.id >= before && d == .real && cfg.norms then normSign r
  return .refl r

/-- Head administrative reductions, shared on terms and propositions. -/
def head? (e : Expr) : P (Option Expr) := do
  let f := e.getAppFn
  let some h ← (match f with
    | .mdata .. => pure (some (mkAppN f.consumeMData e.getAppArgs))
    | .lam .. => if e.isApp then pure (some e.headBeta) else pure none
    | .letE _ _ v b _ => pure (some (mkAppN (b.instantiate1 v) e.getAppArgs))
    | .fvar id => do
      if (← read).zeta then
        pure ((← id.getDecl).value? |>.map (mkAppN · e.getAppArgs))
      else pure none
    | .const n us => do
      if (← read).ext.unfold.contains n then
        let ci ← getConstInfo n
        let some val := ci.value? | throwError "money_unfold: no definition of {n}"
        let body := mkAppN (val.instantiateLevelParams ci.levelParams us) e.getAppArgs
        if ((← getEnv).getProjectionStructureName? n).isSome then
          let v := body.headBeta
          let vfn? ← withTransparency (← read).transparency <| reduceProj? v.getAppFn
          pure (vfn?.map (mkAppN · v.getAppArgs))
        else pure (some body)
      else pure none
    | _ => pure none)
  | return none
  -- Zeta or projection reduction can expose assigned metavariables.
  return some (← instantiateMVars h)

/-- Unfolds a reducible constant application, if enabled. -/
def reducible? (e : Expr) : P (Option Expr) := do
  unless (← read).unfoldReducible && e.getAppFn.isConst do return none
  withTransparency .reducible do unfoldDefinition? e

/-- The numeric domain of a type, if it reduces to `Real`, `Nat` or `Int`. -/
def domain? (type : Expr) : P (Option Domain) := do
  let fromHead (t : Expr) : Option Domain :=
    if t.isConstOf ``Real then some .real
    else if t.isConstOf ``Nat then some .nat
    else if t.isConstOf ``Int then some .int
    else none
  if let some d := fromHead type then return some d
  withTransparency .reducible do return fromHead (← whnf type)

/-- Parse actions. `rewrite` applies a theorem `lift ... = e'` and reparses. -/
inductive Action where
| atom
| cast (d : Domain) (x : Expr)
| num (n : Nat)
| add (x y : Expr)
| mul (x y : Expr)
| neg (x : Expr)
| inv (x : Expr)
| rpow (x y : Expr)
| unary (x : Expr) (f : Expr) (op : Nat → Op)
| max (x y : Expr)
| rewrite (name : Name) (args : Array Expr)
  deriving Inhabited

/-- Selects one of three actions according to the domain. -/
def tri (d : Domain) (r n z : Action) : Action :=
  match d with
  | .real => r
  | .nat => n
  | .int => z

open Translate

/-- Standard instances expected. We check type parameters for heterogeneous operators. -/
def action (d : Domain) (e : Expr) : P Action := do
  if let .lit (.natVal n) := e then return .num n
  let .const f _ := e.getAppFn | return .atom
  let xs := e.getAppArgs
  if xs.size != (← getConstInfo f).type.getNumHeadForalls then return .atom
  let y := xs.back?.getD default
  let x := xs[xs.size - 2]?.getD default
  let rw (n : Name) := Action.rewrite n #[x, y]
  let un (n : Name) := Action.rewrite n #[y]
  let homo (act : Action) : P Action := do
    if (← domain? xs[0]!) == some d && (← domain? xs[1]!) == some d then return act
    else return .atom
  let power (a : Domain) : Action :=
    match d, a with
    | .real, .real => .rpow x y
    | .real, .nat => rw ``rpowN
    | .real, .int => rw ``rpowZ
    | .nat, .nat => rw ``npow
    | .int, .nat => rw ``Translate.zpow
    | _, _ => .atom
  match f with
  | ``OfNat.ofNat =>
    let some n := xs[1]!.rawNatLit? | return .atom
    if d == .int then return .rewrite ``znat #[mkRawNatLit n]
    return .num n
  | ``Zero.zero =>
    if d == .int then return .rewrite ``znat #[mkRawNatLit 0]
    return .num 0
  | ``One.one =>
    if d == .int then return .rewrite ``znat #[mkRawNatLit 1]
    return .num 1
  | ``OfScientific.ofScientific =>
    if d == .real then
      let a := xs[xs.size - 3]!
      if x.isConstOf ``Bool.true then return .rewrite ``sciT #[a, y]
      if x.isConstOf ``Bool.false then return .rewrite ``sciF #[a, y]
    return .atom
  | ``Nat.cast | ``NatCast.natCast =>
    return tri d (.cast .nat y) .atom (un ``znat)
  | ``Int.cast | ``IntCast.intCast => return tri d (.cast .int y) .atom .atom
  | ``HAdd.hAdd => homo (tri d (.add x y) (rw ``nadd) (rw ``zadd))
  | ``HMul.hMul => homo (tri d (.mul x y) (rw ``nmul) (rw ``zmul))
  | ``HSub.hSub => homo (tri d (rw ``rsub) (rw ``nsub) (rw ``zsub))
  | ``HDiv.hDiv => homo (tri d (rw ``rdiv) (rw ``ndiv) .atom)
  | ``HMod.hMod => homo (tri d .atom (rw ``nmod) .atom)
  | ``Add.add | ``Nat.add | ``Int.add =>
    return tri d (.add x y) (rw ``nadd) (rw ``zadd)
  | ``Mul.mul | ``Nat.mul | ``Int.mul =>
    return tri d (.mul x y) (rw ``nmul) (rw ``zmul)
  | ``Sub.sub | ``Nat.sub | ``Int.sub =>
    return tri d (rw ``rsub) (rw ``nsub) (rw ``zsub)
  | ``Div.div | ``Nat.div => return tri d (rw ``rdiv) (rw ``ndiv) .atom
  | ``Neg.neg | ``Int.neg => return tri d (.neg y) .atom (un ``zneg)
  | ``Inv.inv => return tri d (.inv y) .atom .atom
  | ``HPow.hPow | ``Pow.pow =>
    if (← domain? xs[0]!) == some d then
      if let some a ← domain? xs[1]! then return power a
    return .atom
  | ``Real.rpow => return .rpow x y
  | ``Nat.pow => return rw ``npow
  | ``HSMul.hSMul | ``SMul.smul =>
    if d == .real && (← domain? xs[1]!) == some .real then
      if let some a ← domain? xs[0]! then
        return tri a (rw ``rsmul) (rw ``Translate.nsmul) (rw ``Translate.zsmul)
    return .atom
  | ``Real.sqrt => return .unary y sqrtE .sqrt
  | ``Real.log => return .unary y logE .log
  | ``Real.exp => return .unary y expE .exp
  | ``Max.max => return tri d (.max x y) (rw ``nmax) (rw ``zmax)
  | ``Min.min => return tri d (rw ``rmin) (rw ``nmin) (rw ``zmin)
  | ``abs => return tri d (.unary y absE .abs) .atom (un ``zabs)
  | ``Norm.norm =>
    if (← domain? xs[0]!) == some .real then return un ``rnorm
    return .atom
  | ``Dist.dist =>
    if (← domain? xs[0]!) == some .real then return rw ``rdist
    return .atom
  | ``Nat.zero => return .num 0
  | ``Nat.succ => return un ``nsucc
  | ``Int.ofNat => return un ``znat
  | ``Int.toNat => return un ``toN
  | ``Int.natAbs => return un ``nabs
  | ``Int.floor =>
    if (← domain? xs[0]!) == some .real then return .unary y floorE .floor
    return .atom
  | ``Int.ceil =>
    if (← domain? xs[0]!) == some .real then return un ``zceil
    return .atom
  | ``Nat.floor =>
    if (← domain? xs[0]!) == some .real then return un ``nfloor
    return .atom
  | ``Nat.ceil =>
    if (← domain? xs[0]!) == some .real then return un ``nceil
    return .atom
  | _ => return .atom

/-- Record reduction of a source expression. In particular, schedule `money_add` triggers. -/
def record (d : Domain) (e : Expr) (r : Reduction) : P Unit := do
  let mut todo := #[]
  if (← read).triggers then
    if let .const f us := e.getAppFn then
      for name in (← read).ext.add.getD f [] do
        todo := todo.push (mkAppN (mkConst name us) e.getAppArgs)
  if d == .nat && r.id != 0 && r.term.posQ?.isNone then
    let pf := mkApp3 (mkConst ``nn) e r.e r.proof
    modify fun s => { s with inputs := s.inputs.push { x := 0, y := r.id, rel := some .le, pf } }
  if d != .real && (← read).units && !((← get).whole.contains r.id) &&
      ((← get).arena.rat? r.id).isNone then
    let n := if d == .nat then ``nWhole else ``zWhole
    modify fun s => { s with whole := s.whole.insert r.id (mkApp3 (mkConst n) e r.e r.proof) }
  let todo' := todo
  modify fun s => { s with
    cache := s.cache.insert e r
    sources := s.sources.push ⟨d, e, r.id⟩
    agenda := todo'.foldl Array.push s.agenda }

/-- Bounded recursion implementing `parse`; the first argument limits the depth. -/
def parseAux (recursionLimit : Nat) (d : Domain) (e : Expr) : P Reduction :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => withIncRecDepth do
    let e ← instantiateMVars e
    if let some r := (← get).cache[e]? then return r
    let r ← if let some e' ← head? e then parseAux bound d e' else
      match ← action d e with
      | .atom =>
        if let some e' ← reducible? e then parseAux bound d e'
        else atom d e
      | .cast a x => parseAux bound a x
      | .num n =>
        let t ← build (Build.rat (n : Rat))
        if d == .real && n <= 1 then pure (.refl t)
        else if n == 0 then pure ⟨t, liftE d e, mkConst ``nzero⟩
        else pure ⟨t, liftE d e, mkApp (mkConst ``NormLemma.qp_nat) (mkRawNatLit (n - 1))⟩
      | .add x y => build (Build.add (← parseAux bound .real x) (← parseAux bound .real y))
      | .mul x y => build (Build.mul (← parseAux bound .real x) (← parseAux bound .real y))
      | .neg x => build (Build.neg (← parseAux bound .real x))
      | .inv x => build (Build.inv (← parseAux bound .real x))
      | .rpow x y => build (Build.rpow (← parseAux bound .real x) (← parseAux bound .real y))
      | .unary x f op =>
        let x ← parseAux bound .real x
        let t ← build (Build.mk (op x.id))
        pure ((Reduction.refl t).cg f x)
      | .max x y =>
        let x ← parseAux bound .real x
        let y ← parseAux bound .real y
        let t ← build (Build.mk (.max x.id y.id))
        pure ((Reduction.refl t).cg2 maxE x y)
      | .rewrite name args =>
        let h := mkAppN (mkConst name) args
        let rhs := (← inferType h).appArg!
        let r ← parseAux bound .real rhs
        pure (r.via (liftE d e) h)
    record d e r
    return r

/-- Parse arithmetic expression `e` in domain `d`. Certified reduction:
the real lift of `e` equals a term from the DAG. -/
def parse (d : Domain) (e : Expr) : P Reduction :=
  parseAux 1000000000 d e
/-- The name of the lemma transporting a comparison of the given domain and relation to the reals.
-/
def transportName : Domain → Rel → Name
| .real, .le => ``r_le
| .real, .lt => ``r_lt
| .real, .eq => ``r_eq
| .nat, .le => ``n_le
| .nat, .lt => ``n_lt
| .nat, .eq => ``n_eq
| .int, .le => ``z_le
| .int, .lt => ``z_lt
| .int, .eq => ``z_eq

/-- Parses both sides of a comparison and records the resulting real fact. -/
def comparison (d : Domain) (r : Rel) (a b type pf : Expr) (neg : Bool) : P Unit := do
  let x ← parse d a
  let y ← parse d b
  let h :=
    if d == .real && x.proof?.isNone && y.proof?.isNone then pf
    else
      let e := mkApp6 (mkConst (transportName d r)) a b x.e y.e x.proof y.proof
      let q := mkApp2 r.expr x.e y.e
      mkApp4 (mkConst (if neg then ``no else ``yes)) type q e pf
  let g := if d == .nat then ``n_gap else ``z_gap
  let gap := if d == .real then none else
    some (mkApp6 (mkConst g) a b x.e y.e x.proof y.proof)
  let rev := if d == .real then none else
    some (mkApp6 (mkConst g) b a y.e x.e y.proof x.proof)
  let f := (← read).focus
  let inp : Input :=
    if !neg then ⟨x.id, y.id, some r, h, gap, rev, f⟩
    else
      match r with
      | .eq => ⟨x.id, y.id, none, h, gap, rev, f⟩
      | .le =>
        ⟨y.id, x.id, some .lt, mkApp3 (mkConst ``refuteLe) x.e y.e h, rev, gap, f⟩
      | .lt =>
        ⟨y.id, x.id, some .le, mkApp3 (mkConst ``refuteLt) x.e y.e h, rev, gap, f⟩
  modify fun s => { s with inputs := s.inputs.push inp }

/-- A rewritten proof step for a proposition that is not directly a comparison or conjunction, if
one applies. -/
def propStep? (type : Expr) : P (Option Expr) := do
  if let some t ← head? type then return some t
  match type.getAppFn.constName? with
  | some ``And | some ``LE.le | some ``LT.lt | some ``GE.ge
  | some ``GT.gt | some ``Eq | some ``Ne | some ``Not => return none
  | some ``Membership.mem =>
    if type.getAppNumArgs != 5 then return none
    let set := type.appFn!.appArg!
    if set.isAppOf ``Set.Icc || set.isAppOf ``Set.Ico ||
       set.isAppOf ``Set.Ioc || set.isAppOf ``Set.Ioo then
      let t ← withTransparency .all do whnf type
      if t.isAppOf ``And then return some t
    return none
  | _ => reducible? type

/-- Bounded recursion implementing `conjunction?`; the first argument limits the depth. -/
def conjunction?Aux (recursionLimit : Nat) (type : Expr) : P (Option (Expr × Expr)) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => withIncRecDepth do
    if let some t ← propStep? type then conjunction?Aux bound t
    else if type.isAppOfArity ``And 2 then return some (type.appFn!.appArg!, type.appArg!)
    else return none

/-- The two conjuncts of a proposition that decomposes as a conjunction. -/
def conjunction? (type : Expr) : P (Option (Expr × Expr)) :=
  conjunction?Aux 1000000000 type
/-- Bounded recursion implementing `prop`; the first argument limits the depth. -/
def propAux (recursionLimit : Nat) (type pf : Expr) (neg : Bool) : P Unit :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => withIncRecDepth do
    if (← get).seen.contains (type, neg) then return
    modify fun s => { s with seen := s.seen.insert (type, neg) }
    if let some t ← propStep? type then return ← propAux bound t pf neg
    let f := type.getAppFn.constName?
    if f == some ``And then
      if neg then return
      if type.getAppNumArgs != 2 then return
      let a := type.appFn!.appArg!
      let b := type.appArg!
      (propAux bound) a (mkApp3 (mkConst ``And.left) a b pf) false
      (propAux bound) b (mkApp3 (mkConst ``And.right) a b pf) false
      return
    if f == some ``Not || f == some ``Ne then
      let p := if f == some ``Not then type.appArg!
        else mkAppN (mkConst ``Eq type.getAppFn.constLevels!) type.getAppArgs
      if neg then propAux bound p (mkApp2 (mkConst ``nnpos) p pf) false
      else propAux bound p pf true
      return
    let kind : Option (Rel × Bool) :=
      match f with
      | some ``LE.le => some (.le, false)
      | some ``LT.lt => some (.lt, false)
      | some ``GE.ge => some (.le, true)
      | some ``GT.gt => some (.lt, true)
      | some ``Eq => some (.eq, false)
      | _ => none
    if let some (r, swap) := kind then
      let some d ← domain? type.getAppArgs[0]! | return
      let x := type.appFn!.appArg!
      let y := type.appArg!
      comparison d r (if swap then y else x) (if swap then x else y) type pf neg

/-- Parse a proof, or with neg a proof of `¬type`. -/
def prop (type pf : Expr) (neg := false) : P Unit :=
  propAux 1000000000 type pf neg
/-- Processes the statement of a proof term as input to the problem. -/
def proof (pf : Expr) : P Unit := do
  prop (← instantiateMVars (← inferType pf)) pf

/-- Processes the pending proofs in the agenda, up to a limit. -/
def drain (start : Nat := 0) : P Unit := do
  let mut i := start
  while i < (← get).agenda.size do
    if i >= 2000 then throwError "too many money_add triggers"
    proof (← get).agenda[i]!
    i := i + 1

/-- An input proof term with a focus flag. -/
structure Argument where
  /-- The input proof term. -/
  pf : Expr
  /-- Whether the argument is a focus fact, `true` by default. -/
  focus : Bool := true

/-- Parses the argument proofs and hook results into a problem, returning it with the result of
`prepare`. -/
def collect {α : Type} (reader : Reader) (args : Array Argument)
    (hooks : Array Hook) (prepare : P α) : MetaM (Problem × α) := withNewMCtxDepth do
  let m : P α := do
    for arg in args do
      withReader (fun r => { r with focus := arg.focus }) (proof arg.pf)
    let a ← prepare
    drain
    for hook in hooks do
      let start := (← get).agenda.size
      let more ← hook (← get).sources
      for pf in more do proof pf
      drain start
    return a
  let (a, s) ← (m reader).run {}
  return (s.toProblem, a)

end Parser
end OAI.NumberTheory.HeckeWeil.Money
