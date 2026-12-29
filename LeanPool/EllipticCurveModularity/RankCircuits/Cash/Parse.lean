/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Search
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Rule
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.ParseLemmas

/-! # Parsing goals into polynomial problems -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.Parse

open Lean Meta Proof

/-- Settings for reducing expressions during parsing: zeta reduction, expansion limit and names to
unfold. -/
structure Reduce where
  /-- Whether to zeta reduce let bindings. -/
  zeta : Bool := true
  /-- The expansion limit for reduction. -/
  expand : Nat := 8
  /-- The set of names to unfold. -/
  unfold : NameSet := {}

variable (cfg : Reduce)

/-- Bounded recursion implementing `Reduce.head`; the first argument limits the depth. -/
def Reduce.headAux (recursionLimit : Nat) (cfg : Reduce) (e : Expr) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "cash: head recursion limit exhausted"
  | bound + 1 =>
    withIncRecDepth do
      let e := e.consumeMData
      let fn := e.getAppFn
      match fn with
      | .mdata _ f => Reduce.headAux bound cfg (mkAppN f e.getAppArgs)
      | .letE _ _ v body _ => Reduce.headAux bound cfg (mkAppN (body.instantiate1 v) e.getAppArgs)
      | .lam .. =>
        if e.isApp then Reduce.headAux bound cfg e.headBeta else pure e
      | .fvar f =>
        if cfg.zeta || cfg.unfold.contains f.name then
          let d ← f.getDecl
          if let some v := d.value? then
            return ← Reduce.headAux bound cfg (mkAppN (← instantiateMVars v) e.getAppArgs)
        return e
      | .const n _ =>
        if cfg.unfold.contains n then
          if let some e ← delta? e then
            return ← Reduce.headAux bound cfg e
        return e
      | _ => return e

/-- Head-reduce lets, lambda applications and selected definitions.
Also look through metadata. This is intentionally syntactic (e.g. we don't
reduce matches, nor projections from literal structures in general).
-/
def Reduce.head (cfg : Reduce) (e : Expr) : MetaM Expr :=
  Reduce.headAux 1000000000 cfg e
/-- Also expose syntax one step down, at the last argument, for nested triggers
(e.g. arithmetic under casts). -/
def Reduce.prepare (cfg : Reduce) (e : Expr) : MetaM Expr := do
  let e ← cfg.head e
  if let .app f x := e then return mkApp f (← cfg.head x)
  else return e

/-- Context constructing parser problem. -/
structure Ctx extends Base where
  /-- The reduction settings used by the parser. -/
  reduce : Reduce
  /-- The `Field` instance expression for the working type. -/
  field : Expr
  /-- The `LinearOrder` instance expression for the working type. -/
  order : Expr

/-- Record parse skeleton to line up through operations such as additions
and products. -/
inductive Shape
  | atom
  | add (sub : Bool) (x y : Nat)
  | neg (x : Nat)
  | mul (x : Nat) (p : Vec) (y : Nat) (q : Vec)
  | inv (x : Nat) (p : Vec) (r : Vec)
deriving Inhabited

/-- Normalization certificate, x = p. -/
structure N where
  /-- The shape index of the parsed term. -/
  i : Nat
  /-- The source expression that was parsed. -/
  x : Expr
  /-- The normal-form polynomial of the term. -/
  p : Vec
  /-- The deferred proof that the expression equals the value of its polynomial. -/
  pf : Build Expr
deriving Inhabited

/-- Data for transporting a source type into the working field: the embedding, a discreteness flag
and the send map. -/
structure Lift where
  /-- The expression of the lift instance. -/
  e : Expr
  /-- Whether the source order is discrete, so strict inequalities can be sharpened by one. -/
  discrete : Bool
  /-- The expression of the map from the source type into the working field. -/
  send : Expr
deriving Inhabited

/-- How relations in a source type are interpreted in the working field, directly or through a lift.
-/
structure Adapter where
  /-- The source type. -/
  X : Expr
  /-- The linear order instance on the source type. -/
  order : Expr
  /-- The universe level of the source type. -/
  u : Level
  /-- Engine and source in same field (fast path) or a lift. -/
  mode : Option Lift
deriving Inhabited

/-- The parser state: the collected problem together with term shapes, caches, atoms, aliases and
adapters. -/
structure State extends Problem where
  /-- The recorded term shapes, indexed by shape number. -/
  shapes : Array Shape := #[.atom]
  /-- The pairs of shape indices already aligned. -/
  aligned : Std.HashSet (Nat × Nat) := {}
  /-- The cache of parsed results by expression. -/
  cache : Std.HashMap Expr N := {}
  /-- The atomic expressions found so far. -/
  atoms : Array Expr := #[]
  /-- The queue of expressions recorded for later processing. -/
  queue : Array Expr := #[]
  /-- Polynomials recorded as aliases of other polynomials, with equality proofs. -/
  aliases : Std.HashMap Vec (Vec × Build Expr) := {}
  /-- Atom indices grouped into bins by an expression and a natural number. -/
  atomBins : Std.HashMap (Expr × Nat) (List Nat) := {}
  /-- The registered inverses, mapping a polynomial to the parsed data of a term and its inverse. -/
  invs : Std.HashMap Vec (N × N) := {}
  /-- The cached adapter, or its absence, for each source type. -/
  adapters : Std.HashMap Expr (Option Adapter) := {}
deriving Inhabited

/-- The parser monad: a read-only context and mutable parser state over `MetaM`. -/
abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-- Add the polynomial `p` to the factor seeds. -/
def seed (p : Vec) : M Unit :=
  modify fun s => {s with seeds := s.seeds.push p}

/-- Record the term shape `t` and return its index. -/
def shape (t : Shape) : M Nat := do
  let i := (← get).shapes.size
  modify fun s => {s with shapes := s.shapes.push t}
  return i

/-- Record an edge marking the pair of polynomials `p`, `q` as a candidate product. -/
def edge (p q : Vec) : M Unit :=
  modify fun s => {s with edges := s.edges.push (p, q)}

/-- Record a candidate product edge and a multiplication shape for the two factors. -/
def mulShape (x : Nat) (p : Vec) (y : Nat) (q : Vec) : M Nat := do
  edge p q
  shape (.mul x p y q)

/-- Bounded recursion implementing `align`; the first argument limits the depth. -/
def alignAux (recursionLimit : Nat) (i j : Nat) : M Unit :=
  match recursionLimit with
  | 0 => throwError "cash: align recursion limit exhausted"
  | bound + 1 => do
    if i == 0 || j == 0 || i == j then return
    if (← get).aligned.contains (i, j) then return
    modify fun s => {s with aligned := s.aligned.insert (i, j)}
    match (← get).shapes[i]!, (← get).shapes[j]! with
    | .add _ x y, .add _ z w =>
      alignAux bound x z
      (alignAux bound) y w
    | .neg x, .neg z => alignAux bound x z
    | .mul x a y b, .mul z c w d =>
      edge (a + -c) b
      edge (a + -c) d
      edge (b + -d) a
      edge (b + -d) c
      (alignAux bound) x z
      (alignAux bound) y w
    | .inv x a u, .inv z b v =>
      edge (u + -v) a
      edge (u + -v) b
      edge (a + -b) u
      edge (a + -b) v
      (alignAux bound) x z
    | _, _ => pure ()

/--
Zip two shapes; propose factor pairs for monotonicity.
For product, e.g., (c-a)*b, c*(d-b) for ab ≤ cd.
For inverses, use (b-a)*b⁻¹ versus (a⁻¹-b⁻¹)*a.
-/
def align (i j : Nat) : M Unit :=
  alignAux 1000000000 i j
/-- Seed the polynomials of two parsed terms and align their shapes. -/
def alignTerms (x y : N) : M Unit := do
  seed x.p
  seed y.p
  align x.i y.i

/-- Intern an atom. The inexpensive binning assumes head+arity don't change.
-/
def atom (x : Expr) : M N := do
  modify fun s => {s with queue := s.queue.push x}
  let fn := match x.getAppFn with
   | .const n _ => mkConst n
   | .proj n i _ => .proj n i (.bvar 0)
   | f => f
  let key := (fn, x.getAppNumArgs)
  let bin := (← get).atomBins.getD key []
  let mut id := none
  for i in bin do
    if ← withReducibleAndInstances <|
        isDefEq x (← get).atoms[i]! then
      id := some i
      break
  let i ← match id with
    | some i => pure i
    | none =>
      let i := (← get).atoms.size
      if i > 10000 then throwError "cash: too many atoms"
      modify fun s => {s with atoms := s.atoms.push x, atomBins := s.atomBins.insert key (i::bin)}
      pure i
  let x := (← get).atoms[i]!
  seed (.var (Key.atom i))
  return ⟨0, x, .var (Key.atom i), ap ``normAtom #[x]⟩

/-- The largest monomial degree accepted by the sanity check, `2^20`. -/
def maxDegree : Nat := 1048576

/-- Throw an error if the polynomial has excessive degree, coefficient size or number of terms. -/
def sanity (p : Vec) : M Unit := do
  let ok := p.fold (fun a k r => a && Key.degree k ≤ maxDegree &&
    r.num.natAbs.log2 < 32768 && r.den.log2 < 32768) true
  unless ok && p.size < 10000 do throwError "cash: polynomial too big"

/-- The size-checked product of two polynomials, recorded as a factor seed. -/
def product (p q : Vec) : M Vec := do
  if p.size*q.size > 50000 then throwError "cash: polynomial product too big"
  let r := p*q
  sanity r
  seed r
  return r

/-- The parsed sum of two parsed terms, with its proof. -/
def plus (x : Expr) (a b : N) : N :=
  let r := a.p + b.p
  ⟨0, x, r, do ap ``normAdd #[a.x, b.x, ← vl a.p, ← vl b.p, ← vl r, ← a.pf, ← b.pf,
      ← addOk a.p b.p]⟩

/-- The difference of two parsed terms as a polynomial with its proof. -/
def minus (a b : N) : Vec × Build Expr :=
  let q := -b.p
  let r := a.p + q
  ⟨r, do
    let h ← ap ``normNeg #[b.x, ← vl b.p, ← vl q, ← b.pf, ← addOk b.p q]
    ap ``normSub #[a.x, b.x, ← vl a.p, ← vl q, ← vl r, ← a.pf, h, ← addOk a.p q]⟩

/-- Keep sparsity in powers/large products by introducing an auxiliary variable. -/
def compress (a : N) : M N := do
  if a.p.size ≤ max 1 (← read).reduce.expand then return a
  if let some (q, h) := (← get).aliases[a.p]? then
    return ⟨a.i, a.x, q, do apPlain ``aliasRewrite #[a.x, ← vl a.p, ← vl q, ← a.pf, ← h]⟩
  let i := (← get).atoms.size
  if i > 10000 then throwError "cash: too many atoms"
  let b : N := ⟨a.i, a.x, .var (Key.atom i), ap ``normAtom #[a.x]⟩
  let h : Build Expr := do apPlain ``aliasBetween #[a.x, ← vl a.p, ← vl b.p, ← a.pf, ← b.pf]
  let h := h.memo (← mkFreshId)
  let (r, u) := minus a b
  let f : Fact := ⟨⟨r, .eq⟩, { pf := do ap ``aliasFact #[a.x, ← vl r, ← u] }⟩
  seed a.p
  modify fun s => {s with
    atoms := s.atoms.push a.x
    aliases := s.aliases.insert a.p (b.p, h)
    facts := s.facts.push f}
  return b

/-- The two operands of a product, compressed unless one of them is a constant. -/
def operands (a b : N) : M (N × N) := do
  if a.p.asConst?.isSome || b.p.asConst?.isSome then return (a, b)
  return (← compress a, ← compress b)

/-- Bounded recursion implementing `power`; the first argument limits the depth. -/
def powerAux (recursionLimit : Nat) (x : N) (n : Nat) : M N :=
  match recursionLimit with
  | 0 => throwError "cash: power recursion limit exhausted"
  | bound + 1 => do
    let b := (← read).toBase
    let term (i : Nat) := b.app ``powTerm #[x.x, mkRawNatLit i]
    if n == 0 then return ⟨0, term n, 1, ap ``normPowZero #[x.x]⟩
    if n == 1 then
      return ⟨x.i, term n, x.p, do ap ``normPowOne #[x.x, ← vl x.p, ← x.pf]⟩
    let k := n/2
    let u ← compress (← powerAux bound x k)
    let r ← product u.p u.p
    let h : Build Expr := do
      ap ``powDouble #[x.x, mkRawNatLit k, ← vl u.p, ← vl r, ← u.pf, ← mulOk u.p u.p]
    let v : N := ⟨← mulShape u.i u.p u.i u.p, term (k+k), r, h.memo (← mkFreshId)⟩
    if n%2 == 0 then return v
    let (v, w) ← operands v x
    let r ← product v.p w.p
    let h : Build Expr := do
      ap ``powSucc #[x.x, mkRawNatLit (k+k), ← vl v.p, ← vl w.p, ← vl r, ← v.pf, ← w.pf,
          ← mulOk v.p w.p]
    return ⟨← mulShape v.i v.p w.i w.p, term n, r, h.memo (← mkFreshId)⟩

/-- Normalize power by binary squaring. -/
def power (x : N) (n : Nat) : M N :=
  powerAux 1000000000 x n
/-- The parsed inverse of a term, handling zero, constants and previously registered inverses. -/
def inverse (x : Expr) (a : N) : M N := do
  if a.p.isZero then
    return ⟨0, x, 0, do ap ``invZero #[a.x, ← a.pf]⟩
  if let some c := a.p.asConst? then
    let r := Vec.const c.inv
    return ⟨0, x, r, do ap ``invConst #[a.x, ← vl a.p, ← vl r, ← a.pf, ← mulOk a.p r]⟩
  if let some (b, t) := (← get).invs[a.p]? then
    return ⟨0, x, t.p, do ap ``invOther #[a.x, b.x, ← vl a.p, ← vl t.p, ← a.pf, ← b.pf, ← t.pf]⟩
  let t ← atom x
  modify fun s => {s with invs := s.invs.insert a.p (a, t)}
  return t

/-- The natural number denoted by a literal expression or `Nat.zero`, if any. -/
def lit? (e : Expr) := e.rawNatLit? <|> e.nat? <|>
  if e.isConstOf ``Nat.zero then some 0 else none

/-- The parsed form of the natural numeral `k`, possibly arising from a cast. -/
def numeral (e : Expr) (k : Nat) (cast : Bool) : N :=
  ⟨0, e, .const k,
   if k == 0 then ap (if cast then ``normNatZero else ``normZero)
   else if k == 1 && !cast then ap ``normOne
   else ap ``normNat #[mkRawNatLit k]⟩

/--
Try parser primitives. Recognized operations and comparisons are expected
to use canonical instances in the term (the ones coming from Field, order;
for numerals ≥ 2, mathlib's canonical OfNat via Nat.cast).
-/
def primitive? (recur : Expr → M N) (e : Expr) : M (Option N) := do
  if let some k := e.nat? then return some (numeral e k false)
  if e.isAppOfArity ``Inv.inv 3 then
    let a ← compress (← recur e.appArg!)
    seed a.p
    let r ← inverse e a
    return some {r with i := ← shape (.inv a.i a.p r.p)}
  if e.isAppOfArity ``Neg.neg 3 then
    let a ← recur e.appArg!
    let q := -a.p
    return some ⟨← shape (.neg a.i), e, q,
        do ap ``normNeg #[a.x, ← vl a.p, ← vl q, ← a.pf, ← addOk a.p q]⟩
  if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
    return (lit? e.appArg!).map fun k => numeral e k true
  let add := e.isAppOfArity ``HAdd.hAdd 6
  let sub := e.isAppOfArity ``HSub.hSub 6
  let mul := e.isAppOfArity ``HMul.hMul 6
  let pow := e.isAppOfArity ``HPow.hPow 6
  if add || sub || mul || pow then
    let args := e.getAppArgs
    let K := (← read).K
    unless ← withReducibleAndInstances <| isDefEq K args[0]! <&&>
        isDefEq (if pow then mkConst ``Nat else K) args[1]! do
      return none
  let pow' := e.isAppOfArity ``Pow.pow 5
  if pow' then
    unless ← withReducibleAndInstances (isDefEq e.getAppArgs[1]! (mkConst ``Nat)) do return none
  if pow || pow' then
    let some n := lit? e.appArg! | return none
    if n > maxDegree then return none
    let a ← recur e.appFn!.appArg!
    return some { ← power a n with x := e }
  let add := add || e.isAppOfArity ``Add.add 4
  let sub := sub || e.isAppOfArity ``Sub.sub 4
  let mul := mul || e.isAppOfArity ``Mul.mul 4
  unless add || sub || mul do return none
  let a ← recur e.appFn!.appArg!
  let b ← recur e.appArg!
  if add then return some {plus e a b with i := ← shape (.add false a.i b.i)}
  if sub then
    let (p, h) := minus a b
    return some ⟨← shape (.add true a.i b.i), e, p, h⟩
  let (a, b) ← operands a b
  let r ← product a.p b.p
  return some ⟨← mulShape a.i a.p b.i b.p, e, r,
      do ap ``normMul #[a.x, b.x, ← vl a.p, ← vl b.p, ← vl r,
                                         ← a.pf, ← b.pf, ← mulOk a.p b.p]⟩

/-- Bounded recursion implementing `parse`; the first argument limits the depth. -/
def parseAux (recursionLimit : Nat) (e : Expr) : M N :=
  match recursionLimit with
  | 0 => throwError "cash: parse recursion limit exhausted"
  | bound + 1 =>
    let go (e : Expr) : M N := do
      if let some r ← primitive? (parseAux bound) e then return r
      let b := (← read).toBase
      for rule in (← triggers e).rw do
        if let some a ← rule.apply? b e then
          let t ← parseAux bound a.type.consumeMData.appArg!
          return ⟨t.i, e, t.p, do
            return mkApp6 (mkConst ``Eq.trans [b.u.succ])
              b.K e t.x (← vl t.p) a.pf (← t.pf)⟩
      atom e
    withIncRecDepth do
      Core.checkSystem "cash parser"
      let e ← (← read).reduce.prepare e
      if let some r := (← get).cache[e]? then return r
      let r ← go e
      sanity r.p
      let r := {r with pf := r.pf.memo (← mkFreshId)}
      modify fun s => {s with cache := s.cache.insert e r}
      return r

/-- Parse an expression into a polynomial normal form with a proof. -/
def parse (e : Expr) : M N :=
  parseAux 1000000000 e

/-- The universe level `u` such that `X` lives in `Type u`, if `X` is a type. -/
def level? (X : Expr) : MetaM (Option Level) := do
  let .sort l ← whnf (← inferType X) | return none
  return l.normalize.dec

/-- The cached adapter from the source type `X` to the working field, if one exists. -/
def adapter (X : Expr) : M (Option Adapter) := do
  if let some r := (← get).adapters[X]? then return r
  let r ← go (← read)
  modify fun s => {s with adapters := s.adapters.insert X r}
  return r
where
  go (b : Ctx) : MetaM (Option Adapter) := do
    if ← withReducibleAndInstances <| isDefEq X b.K then
      return some ⟨X, b.order, b.u, none⟩
    let some u ← level? X | return none
    let type := mkApp4 (mkConst ``Embedding [b.u, u]) X b.K b.field b.order
    let some e ← synthInstance? type | return none
    let term ← withTransparency .all <| whnf e
    unless term.isAppOfArity ``Embedding.mk 9 do return none
    let xs := term.getAppArgs
    let disc ← whnf xs[7]!
    return some ⟨X, xs[4]!, u, some ⟨e, disc.isConstOf ``Bool.true, xs[5]!⟩⟩

/-- A relation between two terms of a type: the type, the relation kind and both sides. -/
structure Basic where
  /-- The type in which the relation lives. -/
  X : Expr
  /-- The relation kind. -/
  k : Kind
  /-- The left-hand side. -/
  x : Expr
  /-- The right-hand side. -/
  y : Expr

/-- Comparison up to negation(s). -/
structure View where
  /-- The underlying basic relation. -/
  data : Basic
  /-- Whether the relation is negated. -/
  neg : Bool
  /-- From original proof to indicated. -/
  lift : Expr → Expr := id

/-- Bounded recursion implementing `view`; the first argument limits the depth. -/
def viewAux (recursionLimit : Nat) (cfg : Reduce) (type : Expr) (neg : Bool) : MetaM (Option View)
    :=
  match recursionLimit with
  | 0 => throwError "cash: view recursion limit exhausted"
  | bound + 1 =>
    withIncRecDepth do
      let e ← cfg.head type
      -- Peel syntactic negation and Ne.
      let mut body? := none
      if e.isAppOfArity ``Not 1 then body? := some e.appArg!
      if e.isAppOfArity ``Ne 3 then
        body? := some (mkAppN (mkConst ``Eq e.getAppFn.constLevels!) e.getAppArgs)
      if let some p := body? then
        if !neg then return ← viewAux bound cfg p true
        return (← viewAux bound cfg p false).map fun v =>
          {v with lift := fun pf => v.lift (mkApp2 (mkConst ``Classical.byContradiction) p pf) }
      let basic? : Option Basic :=
        match_expr e with
        | LE.le X _ x y => some ⟨X, .ge, x, y⟩
        | LT.lt X _ x y => some ⟨X, .gt, x, y⟩
        | GE.ge X _ x y => some ⟨X, .ge, y, x⟩
        | GT.gt X _ x y => some ⟨X, .gt, y, x⟩
        | Eq X x y => some ⟨X, .eq, x, y⟩
        | _ => none
      return basic?.map fun c => {data := c, neg}

/-- Decompose a proposition, possibly negated, into a view of it as a basic relation. -/
def view (cfg : Reduce) (type : Expr) (neg := false) : MetaM (Option View) :=
  viewAux 1000000000 cfg type neg
/-- A literal together with a map turning a proof of the source relation into a proof of the
literal. -/
structure Transform where
  /-- The resulting polynomial literal. -/
  lit : Lit
  /-- The proof transformer from the source relation to the literal. -/
  f : Expr → Build Expr

/-- Precompose the proof transformer with the expression function `k`. -/
def Transform.pre (t : Transform) (k : Expr → Expr) : Transform :=
  { t with f := t.f ∘ k }

/-- The transformation turning a relation between `a` and `b` into the sign condition on `b - a`. -/
def certifyCore (k : Kind) (a b : N) : Transform :=
  let (r, h) := minus b a
  ⟨⟨r, k⟩, fun x => do ap ``certify #[kindExpr k, a.x, b.x, ← vl r, ← h, x]⟩

/-- Translate the relation `x k y` in the adapter's source type into a literal in the working field.
-/
def transform (d : Adapter) (k : Kind) (x y : Expr) : M Transform := do
  let some l := d.mode
    | do
      let xx ← parse x
      let yy ← parse y
      alignTerms xx yy
      return certifyCore k xx yy
  let b := (← read).toBase
  let xx ← parse (mkApp l.send x)
  let yy ← parse (mkApp l.send y)
  alignTerms xx yy
  let pre := fun n => mkApp4 (mkConst n [b.u, d.u]) b.K b.setup d.X l.e
  if k == .gt && l.discrete then
    seed (yy.p + -xx.p)
    let one := b.app ``eps
    let xx := plus (b.app ``node #[xx.x, one]) xx (numeral one 1 false)
    return (certifyCore .ge xx yy).pre fun pf =>
      mkApp4 (pre ``sendGap) x y rflTrue pf
  else
    return (certifyCore k xx yy).pre fun pf =>
      mkApp4 (pre ``sendCmp) (kindExpr k) x y pf

/-- The transformation of a single possibly negated relation, or `none` for a negated equality. -/
def single (v : View) (d : Adapter) : M (Option Transform) := do
  let ⟨_, k, x, y⟩ := v.data
  if !v.neg then return some ((← transform d k x y).pre v.lift)
  if k == .eq then return none
  let (k', lemmaName) := if k == .gt then (Kind.ge, ``negLT) else (.gt, ``negLE)
  return some <| (← transform d k' y x).pre fun pf =>
    mkApp5 (mkConst lemmaName [d.u]) d.X d.order x y (v.lift pf)

/-- Record a two-literal clause derived from a disjunction of two relations. -/
def emitOr (p q pf : Expr) (x y : Transform) : M Bool := do
  let f : Build Expr := do
    let a ← x.f (.bvar 0)
    let b ← y.f (.bvar 0)
    return mkAppN (mkConst ``Or.imp) #[p, ← x.lit.prop, q, ← y.lit.prop,
      mkLambda `h .default p a, mkLambda `h .default q b, pf]
  modify fun s => {s with clauses := s.clauses.push ⟨x.lit, y.lit, f⟩}
  return true

/-- Add a viewed hypothesis to the problem, splitting a disequality into a disjunction of strict
inequalities. -/
def parseView (v : View) (pf : Expr) : M Bool := do
  let some d ← adapter v.data.X | return false
  if let some t ← single v d then
    modify fun s => {s with facts := s.facts.push ⟨t.lit, {pf := t.f pf}⟩}
    return true
  -- Negative equality
  let ⟨_, _, x, y⟩ := v.data
  let lt := mkApp3 (mkConst ``Proof.cmp [d.u]) d.X d.order (kindExpr .gt)
  emitOr (mkApp2 lt x y) (mkApp2 lt y x)
    (mkApp5 (mkConst ``neCases [d.u]) d.X d.order x y (v.lift pf))
    (← transform d .gt x y) (← transform d .gt y x)

/-- A hypothesis to add: either a single relation or a disjunction of two relations. -/
inductive Claim where
  | one (v : View) (pf : Expr)
  | or (x y : View) (p q pf : Expr)

/-- The source type of the (first) relation of a claim. -/
def Claim.type : Claim → Expr
  | .one v _ => v.data.X
  | .or v .. => v.data.X

/-- Add a claim to the problem, returning whether it could be interpreted. -/
def Claim.add : Claim → M Bool
  | .one v pf => parseView v pf
  | .or x y p q pf => do
    if let some d ← adapter x.data.X then
      if let some d' ← adapter y.data.X then
        if let some x ← single x d then
          if let some y ← single y d' then
            return ← emitOr p q pf x y
    return false

/-- Bounded recursion implementing `gather`; the first argument limits the depth. -/
def gatherAux (recursionLimit : Nat) (cfg : Reduce) (type pf : Expr) (out : Array Claim) : MetaM
    (Array Claim × Bool) :=
  match recursionLimit with
  | 0 => throwError "cash: gather recursion limit exhausted"
  | bound + 1 =>
    withIncRecDepth do
      Core.checkSystem "cash gathering"
      let e ← cfg.head type
      if e.isAppOfArity ``And 2 then
        let (out, p) ← gatherAux bound cfg e.appFn!.appArg! (.proj ``And 0 pf) out
        let (out, q) ← gatherAux bound cfg e.appArg! (.proj ``And 1 pf) out
        return (out, p && q)
      if e.isAppOfArity ``Or 2 then
        let p := e.appFn!.appArg!
        let q := e.appArg!
        if let some x ← view cfg p then
          if let some y ← view cfg q then
            return (out.push (.or x y p q pf), true)
        return (out, false)
      if let some v ← view cfg e then return (out.push (.one v pf), true)
      return (out, false)

/-- Append claims. Also return whether the whole assertion was processed. -/
def gather (cfg : Reduce) (type pf : Expr) (out : Array Claim := #[]) : MetaM (Array Claim × Bool)
    :=
  gatherAux 1000000000 cfg type pf out
/-- Add all claims, returning whether every one of them was accepted. -/
def addAll (claims : Array Claim) : M Bool := do
  let mut all := true
  for c in claims do
    if !(← c.add) then all := false
  return all

/-- Apply fact rules on atoms. This is per parsed atomic form; memo on resulting type. -/
def flush : M Unit := do
  let mut i := 0
  let b ← read
  let mut seen : ExprSet := {}
  while i < (← get).queue.size do
    Core.checkSystem "cash facts"
    let x := (← get).queue[i]!
    for rule in (← triggers x).facts do
      if let some a ← rule.apply? b.toBase x then
        if seen.contains a.type then continue
        seen := seen.insert a.type
        if seen.size > 5000 then throwError "cash: too many facts"
        let (cs, _) ← gather b.reduce a.type a.pf
        discard <| addAll cs
    i := i+1

/-- Parse an extra seed term (for controlling factors). -/
def hint (x : Expr) : M Unit := do
  let some d ← adapter (← inferType x)
    | throwError "cash: unsupported seed {x}"
  match d.mode with
  | none => seed (← parse x).p
  | some l => seed (← parse (mkApp l.send x)).p

end OAI.NumberTheory.RankCircuits.Cash.Parse
