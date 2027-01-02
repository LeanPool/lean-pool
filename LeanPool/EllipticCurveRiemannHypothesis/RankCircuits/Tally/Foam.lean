/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.FoamRules

/-! # The foam tactic -/

public meta section

namespace OAI.NumberTheory.RankCircuits.Foam

open Lean Meta Elab Tactic
open Growth NSA

/-- The configuration of the foam tactic with flags `zetaDelta`, `side` and `sharp`. -/
structure Config where
  /-- The `zetaDelta` flag of the foam tactic configuration, false by default. -/
  zetaDelta : Bool := false
  /-- The `side` flag of the foam tactic configuration, false by default. -/
  side : Bool := false
  /-- The `sharp` flag of the foam tactic configuration, false by default. -/
  sharp : Bool := false
  deriving Inhabited

/-- A link between a residue expression and its hyper expression, with a proof of their match. -/
structure Link where
  /-- The residue expression of the link. -/
  res : Expr
  /-- The hyper expression corresponding to the residue expression. -/
  hyp : Expr
  /-- The proof that the residue and hyper expressions match. -/
  proof : Expr
  deriving Inhabited

/-- The context of foam: the scale, whether translating residues to hypers, and the configuration.
-/
structure Info where
  /-- The expression for the scale used by foam. -/
  scale : Expr
  /-- The flag indicating that residues are being translated to hypers. -/
  res : Bool -- translating residue to hyper
  /-- The foam tactic configuration in use. -/
  config : Config

/-- The state of foam: a memo table, side conditions and pending goals. -/
structure Cache where
  /-- The memo table from expressions to their links. -/
  memo : Std.HashMap Expr Link := ∅
  /-- The map from side condition expressions to their metavariables. -/
  sides : Std.HashMap Expr MVarId := ∅
  /-- The array of pending goal metavariables. -/
  pending : Array MVarId := #[]

/-- The foam monad over `MetaM`. -/
abbrev M := ReaderT Info (StateRefT Cache MetaM)

/-- Creates or reuses a metavariable for the side condition `p`. -/
def need (p : Expr) : M Expr := do
  if let some id := (← get).sides[p]? then return .mvar id
  let e ← mkFreshExprSyntheticOpaqueMVar p
  modify fun s =>
      { s with sides := s.sides.insert p e.mvarId!, pending := s.pending.push e.mvarId! }
  return e

/-- Applies a named matching rule to the arguments, creating side goals, and returns the resulting
link. -/
def applyRule (r : Name) (args : Array Expr) : M Link := do
  let mut proof ← mkAppM r args
  if let .forallE _ p _ i ← inferType proof then
    let x ← if i.isInstImplicit then synthInstance p else need p
    proof := mkApp proof x
  let t ← inferType proof
  if t.isAppOfArity ``Matches 3 then
    return ⟨t.getArg! 1, t.getArg! 2, proof⟩
  if t.isAppOfArity ``Iff 2 then
    return ⟨t.getArg! 0, t.getArg! 1, proof⟩
  throwError "bad foam rule result {t}"

/-- Bounded recursion implementing `head`; the first argument limits the depth. -/
def headAux (recursionLimit : Nat) (e : Expr) (zetaDelta : Bool) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => withIncRecDepth do
    let e' := e.headBeta
    if e' != e then return ← headAux bound e' zetaDelta
    let f? ← match e.getAppFn with
      | .mdata _ f => pure (some f)
      | .letE _ _ v f _ => pure (some (f.instantiate1 v))
      | .fvar id => if zetaDelta then id.getValue? else pure none
      | _ => pure none
    let some f := f? | return e
    (headAux bound) (mkAppN f e.getAppArgs) zetaDelta

/-- The head normal form of an expression, with a large recursion fuel. -/
def head (e : Expr) (zetaDelta : Bool) : MetaM Expr :=
  headAux 1000000000 e zetaDelta

/-- Bounded recursion implementing `link`; the first argument limits the depth. -/
def linkAux (recursionLimit : Nat) (e : Expr) : M Link :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 =>
    let step (e : Expr) : M Link := do
      let G := (← read).scale
      let res := (← read).res
      let bin (r : Name) (x y : Expr) : M Link := do
        applyRule r #[(← linkAux bound x).proof, (← linkAux bound y).proof]
      let atom : M Link := applyRule (if res then ``Matches.of_val else ``Matches.of_res) #[G,e]
      let some n := e.getAppFn.constName? | atom
      match n, e.getAppArgs with
      | ``HAdd.hAdd, #[_,_,_,_,x,y] => bin ``Matches.add x y
      | ``HSub.hSub, #[_,_,_,_,x,y] => bin ``Matches.sub x y
      | ``HMul.hMul, #[_,_,_,_,x,y] => bin ``Matches.mul x y
      | ``HDiv.hDiv, #[_,_,_,_,x,y] => bin ``Matches.div x y
      | ``HPow.hPow, #[_,t,_,_,x,m] =>
        if ← isDefEq t (mkConst ``Nat) then applyRule ``Matches.pow #[(← linkAux bound x).proof,m]
        else atom
      | ``Min.min, #[_,_,x,y] => bin ``Matches.min x y
      | ``Max.max, #[_,_,x,y] => bin ``Matches.max x y
      | ``Neg.neg, #[_,_,x] => applyRule ``Matches.neg #[(← linkAux bound x).proof]
      | ``Inv.inv, #[_,_,x] => applyRule ``Matches.inv #[(← linkAux bound x).proof]
      | ``abs, #[_,_,_,x] => applyRule ``Matches.abs #[(← linkAux bound x).proof]
      | ``Scale.R.sqrt, #[_,x] | ``hsqrt, #[x] =>
        applyRule ``Matches.sqrt #[(← linkAux bound x).proof]
      | ``Scale.res, #[_,x] => applyRule ``Matches.of_res #[G,x]
      | ``Scale.R.val, #[g,x] =>
        if ← withReducible (isDefEq G g) then applyRule ``Matches.of_val #[G,x]
        else atom
      | ``Scale.ofReal, #[_,x] | ``std, #[_,x] => applyRule ``Matches.ofReal #[G,x]
      | ``OfNat.ofNat, #[_,m,_] =>
        match m.rawNatLit? with
        | some 0 => applyRule ``Matches.zero #[G]
        | some 1 => applyRule ``Matches.one #[G]
        | some _ => applyRule ``Matches.ofNat #[G,m]
        | _ => atom
      | ``Nat.cast, #[_,_,m] => applyRule ``Matches.natCast #[G,m]
      | ``Int.cast, #[_,_,m] => applyRule ``Matches.intCast #[G,m]
      | ``Rat.cast, #[_,_,m] => applyRule ``Matches.ratCast #[G,m]
      | _, _ => atom
    withIncRecDepth do
      let e ← head e (← read).config.zetaDelta
      if let some w := (← get).memo[e]? then return w
      let w ← step e
      modify fun s => { s with memo := s.memo.insert e w }
      return w

/-- The link of an expression, with a large recursion fuel. -/
def link (e : Expr) : M Link :=
  linkAux 1000000000 e
/-- The kinds of relations handled: almost-less-or-equal, almost-equal, growth and much-less. -/
inductive Kind where | ale | aeq | grow | much
deriving Inhabited

/-- The parsed shape of a relation: the original, its kind, field, sides and optional coarse scale.
-/
structure Shape where
  /-- The original relation expression before parsing. -/
  start : Expr
  /-- The kind of the parsed relation. -/
  kind : Kind
  /-- The expression for the field of the relation. -/
  field : Expr
  /-- The left-hand side of the relation. -/
  x : Expr
  /-- The right-hand side of the relation. -/
  y : Expr
  /-- The optional coarse scale expression of the relation. -/
  coarse : Option Expr := none
deriving Inhabited

/-- Instantiates metavariables and fails if any remain. -/
def ready (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "unexpected mvar in foam input {e}"
  return e

/-- Parses an expression as a relation of a recognized kind. -/
def parse (e : Expr) (zetaDelta : Bool) : MetaM Shape := do
  let start ← ready e
  let mut p ← head start zetaDelta
  if p.isAppOf ``Scale.Mod || p.isAppOf ``Scale.Tiny then
    if let some e ← unfoldDefinition? p then p := e
  match p.getAppFn.constName?, p.getAppArgs with
  | some ``Eq, #[k,x,y] => return ⟨start,.aeq,k,x,y,none⟩
  | some ``LE.le, #[k,_,x,y] => return ⟨start,.ale,k,x,y,none⟩
  | some ``AlmostEq, #[k,_,_,s,x,y] => return ⟨start,.aeq,k,x,y,some s⟩
  | some ``AlmostLE, #[k,_,_,s,x,y] => return ⟨start,.ale,k,x,y,some s⟩
  | some ``Grow, #[k,_,_,s,x,y] => return ⟨start,.grow,k,x,y,some s⟩
  | some ``Much, #[k,_,_,s,x,y] => return ⟨start,.much,k,x,y,some s⟩
  | _, _ => throwError "unsupported foam comparison:{indentExpr p}"

/-- The scale `g` of the residue field in the relation. -/
def inferScale (r : Shape) : MetaM Expr := do
  let k ← withReducible <| whnf r.field
  let_expr Scale.R g := k | throwError "expected residue field in {r.start}"
  return g

/-- A rewrite from one proposition to another with an `Iff` proof. -/
structure Rewrite where
  /-- The proposition being rewritten. -/
  start : Expr
  /-- The proposition obtained by the rewrite. -/
  stop : Expr
  /-- The proof of the `Iff` between `start` and `stop`. -/
  iffProof : Expr
deriving Inhabited

/-- Converts a parsed relation into its rewrite, linking both sides. -/
def convert (r : Shape) : M Rewrite := do
  let info ← read
  unless info.res || r.coarse.isSome do throwError "defoam expects coarse relation"
  let x ← link r.x
  let y ← link r.y
  let coarse := if !info.res && info.config.sharp then none else r.coarse
  let w ← if let some s := coarse then
      let n := match r.kind with
        | .aeq => ``Matches.iff_aeq
        | .ale => ``Matches.iff_ale
        | .grow => ``Matches.iff_grow
        | .much => ``Matches.iff_much
      applyRule n #[x.proof,y.proof,(← link s).proof]
    else match r.kind with
      | .aeq => applyRule ``Matches.iff_eq #[x.proof,y.proof]
      | .ale => applyRule ``Matches.iff_le #[x.proof,y.proof]
      | _ => throwError "sharp defoam expects AlmostEq or AlmostLE"
  let q ← if info.res then pure ⟨w.res,w.hyp,w.proof⟩
          else pure (Rewrite.mk w.hyp w.res (← mkAppM ``Iff.symm #[w.proof]))
  unless ← isDefEq q.start r.start do
    throwError "foam source mismatch:{indentExpr q.start}\nvs:{indentExpr r.start}"
  return q

/-- Bounded recursion implementing `combine`; the first argument limits the depth. -/
def combineAux (recursionLimit : Nat) (ids : Array MVarId) : MetaM (Expr × (Expr → MetaM Unit)) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    if ids.size < 2 then
      let some i := ids[0]? | throwError "empty foam (combineAux bound)"
      return (← i.getType, i.assignIfDefEq)
    let n := ids.size/2
    let (p,k) ← combineAux bound ids[:n]
    let (q,l) ← combineAux bound ids[n:]
    return (mkAnd p q, fun h => do
      k (mkApp3 (mkConst ``And.left) p q h)
      l (mkApp3 (mkConst ``And.right) p q h))

/-- Combines the pending side goals into a single goal, with a large recursion fuel. -/
def combine (ids : Array MVarId) : MetaM (Expr × (Expr → MetaM Unit)) :=
  combineAux 1000000000 ids
open Qq in
/-- Discharges the pending side goals with the tropical prover. -/
def discharge (ids : Array MVarId) (useContext zetaDelta : Bool) (facts : Array Expr) : MetaM
    Unit := do
  unless ids.isEmpty do
    let (goal,next) ← combine ids
    let proof ← try
      Tropic.proveMeta RTrop.hook { zetaDelta } useContext goal (some q((fixed ℝ).El)) facts
    catch e =>
      let .error .. := e | throw e
      throwError "failed foam side condition(s):{indentExpr goal}\n{e.toMessageData}"
    next (← ready proof)

open Parser.Tactic (optConfig location)

/-- Elaborates the configuration options of the `foam` and `defoam` tactics and term forms into a
`Config`. -/
declare_term_config_elab elabConfig Config

/-- The shared argument syntax of `foam` and `defoam`: configuration, an optional `only` and a list
of terms. -/
syntax foamArgs := optConfig (ppSpace &"only")? (ppSpace "[" term,* "]")?

/-- The `foam` tactic, rewriting expressions in the goal or at given locations and discharging the
side conditions. -/
scoped syntax (name := foamTac) &"foam" foamArgs (location)? : tactic
/-- The `defoam` tactic, the variant of `foam` that takes a term before its arguments, applied at
given locations. -/
scoped syntax (name := defoamTac) &"defoam" ppSpace term:max foamArgs (location)? : tactic

/-- The `foam%` term syntax, the term-level form of the `foam` tactic. -/
scoped syntax:max (name := foamTerm) "foam%" foamArgs ppSpace " => " term : term
/-- The `defoam%` term syntax, the term-level form of the `defoam` tactic. -/
scoped syntax:max (name := defoamTerm) "defoam%" ppSpace term:max foamArgs ppSpace " => " term :
    term

/-- Elaborates a syntax term, synthesizes pending metavariables and instantiates it. -/
def completeTerm (s : Syntax) (type? : Option Expr := none) : TermElabM Expr := do
  let x ← Term.withSynthesize <| Term.elabTermEnsuringType s type?
  ready x

/-- Processes the foam arguments and expressions into rewrites and side goals. -/
def process (g? : Option Term) (args : TSyntax ``foamArgs) (es : Array Expr) :
    TermElabM (Array Rewrite × Array MVarId) := do
  let `(foamArgs| $cfg:optConfig $[only%$o]? $[[$ts,*]]?) := args | throwUnsupportedSyntax
  let config ← elabConfig cfg
  let facts ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => completeTerm t
  let rs ← es.mapM (parse · config.zetaDelta)
  let some first := rs[0]? | throwError "no expressions to foam"
  let scale ← match g? with
    | some g => completeTerm g (some (mkConst ``Scale))
    | none => inferScale first
  let (ws, cache) ← ((rs.mapM convert).run { scale, config, res := g?.isNone }).run {}
  if config.side then return (ws, cache.pending)
  discharge cache.pending o.isNone config.zetaDelta facts
  return (ws, #[])

/-- The proof of the stop proposition from the start by `Iff.mp`. -/
def Rewrite.cast (r : Rewrite) (h : Expr) : Expr :=
  mkApp4 (mkConst ``Iff.mp) r.start r.stop r.iffProof h

/-- Executes the foam tactic at the given locations. -/
def act (g? : Option Term) (args : TSyntax ``foamArgs) (loc : Option (TSyntax ``location)) :
    TacticM Unit := withMainContext do
  let .targets hs target := expandOptLocation (mkNullNode (loc.toArray.map (·.raw)))
    | throwError "use explicit locations with foam"
  let hs := (← getFVarIds hs).toList.eraseDups.toArray
  let ds ← hs.mapM (fun h => h.getDecl)
  if ds.any (·.isImplementationDetail) then throwError "cannot foam implementation detail"
  let mut goal ← getMainGoal
  let mut es := ds.map (·.type)
  if target then es := es.push (← goal.getType)
  let (ws, sides) ← process g? args es
  if target then
    let some w := ws.back? | throwError "missing foam result"
    goal ← goal.replaceTargetEq w.stop (← mkAppM ``propext #[w.iffProof])
  unless hs.isEmpty do
    let new : Array Hypothesis := (ds.zip ws).map fun (d,w) =>
      { userName := d.userName, type := w.stop, value := w.cast d.toExpr }
    let (_, goal') ← goal.assertHypotheses new
    goal ← goal'.tryClearMany hs
  replaceMainGoal (goal :: sides.toList)

/-- The elaborator of the `foam` and `defoam` tactics. -/
@[tactic foamTac, tactic defoamTac]
def evalFoam : Tactic
  | `(tactic| foam $as:foamArgs $[$loc:location]?) => act none as loc
  | `(tactic| defoam $g $as:foamArgs $[$loc:location]?) => act (some g) as loc
  | _ => throwUnsupportedSyntax

/-- Proves a term by applying the foam rewrite to a given proof. -/
def prove (g? : Option Term) (args : TSyntax ``foamArgs) (p : Syntax) : TermElabM Expr := do
  let h ← completeTerm p
  let (ws, sides) ← process g? args #[← inferType h]
  unless sides.isEmpty do throwError "+side unsupported in foam term"
  let some w := ws[0]? | throwError "missing foam result"
  return w.cast h

/-- The elaborator of the `foam%` and `defoam%` term syntaxes. -/
@[term_elab foamTerm, term_elab defoamTerm]
def elabFoam : Term.TermElab
  | `(foam% $as:foamArgs => $p), _ => prove none as p
  | `(defoam% $g $as:foamArgs => $p), _ => prove (some g) as p
  | _, _ => throwUnsupportedSyntax

end OAI.NumberTheory.RankCircuits.Foam
