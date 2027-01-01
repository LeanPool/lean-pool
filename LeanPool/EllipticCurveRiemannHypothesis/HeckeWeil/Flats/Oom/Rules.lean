/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.Arithmetic

/-! # Normalization and comparison facts for `oom` -/

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

open Lean Meta

public theorem eq_bwd (x y : ℕ) : y = x → x = y := Eq.symm
public theorem eq_le (x y : ℕ) : x = y → x ≤ y := le_of_eq

public meta section

/-- The tag attribute `@[oom_inline]`, marking definitions to unfold everywhere in `oom`
normalization. -/
initialize inlineAttr : TagAttribute ←
  registerTagAttribute `oom_inline
    "Unfold this definition everywhere in syntactic oom normalization"

/-- Simple beta-eta-zeta-projection normalization (only immediate projection
reductions, optional zeta-delta). Cache per call. -/
structure Normalizer where
  /-- Mutable per-call cache mapping expressions to their normalized forms. -/
  cache : IO.Ref (Std.HashMap Expr Expr)
  /-- Whether normalization also performs zeta-delta reduction of local definitions. -/
  zetaDelta : Bool

/-- A `Normalizer` with an empty cache and the given `zetaDelta` setting. -/
def normalizer (zetaDelta := false) : MetaM Normalizer :=
  return ⟨← IO.mkRef {}, zetaDelta⟩

/-- Bounded recursion implementing `Normalizer.norm`; the first argument limits the depth. -/
def Normalizer.normAux (recursionLimit : Nat) (n : Normalizer) (e : Expr) : MetaM Expr :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 =>
    let go : MetaM Expr := do
      match e with
      | .mdata _ x => n.normAux bound x
      | .letE _ _ x b _ => n.normAux bound (b.instantiate1 (← n.normAux bound x))
      | .app f x =>
        let f ← n.normAux bound f
        let x ← n.normAux bound x
        if f.isLambda then return ← n.normAux bound (f.bindingBody!.instantiate1 x)
        if let some name := f.getAppFn.constName? then
          if let some p ← getProjectionFnInfo? name then
            if f.getAppNumArgs == p.numParams && x.isAppOf p.ctorName then
              if let some z := x.getAppArgs[p.numParams + p.i]? then return z
        return e.updateApp! f x
      | .lam _ d b _ => return (e.updateLambdaE! (← n.normAux bound d) (← n.normAux bound b)).eta
      | .forallE _ d b _ => return e.updateForallE! (← n.normAux bound d) (← n.normAux bound b)
      | .proj _ _ x => return e.updateProj! (← n.normAux bound x)
      | .fvar id =>
        if n.zetaDelta then
          if let some v := (← id.getDecl).value? then
            return ← n.normAux bound (← instantiateMVars v)
        return e
      | .sort u => return .sort u.normalize
      | .const k us =>
        if inlineAttr.hasTag (← getEnv) k then
          if let some v ← delta? e then return ← n.normAux bound v
        return .const k (us.map Level.normalize)
      | _ => return e
    do
      if let some r := (← n.cache.get)[e]? then return r
      let r ← go
      n.cache.modify (·.insert e r)
      return r

/-- The normal form of `e`, computed within a fixed fuel bound. -/
def Normalizer.norm (n : Normalizer) (e : Expr) : MetaM Expr :=
  Normalizer.normAux 1000000000 n e
/-- The comparison relations `≤`, `<` and `=`. -/
inductive Rel
  | le | lt | eq
  deriving BEq, Inhabited

/-- A comparison: two expressions and the relation between them. -/
structure Cmp where
  /-- The left-hand expression of the comparison. -/
  x : Expr
  /-- The right-hand expression of the comparison. -/
  y : Expr
  /-- The relation holding between `x` and `y`. -/
  rel : Rel
  deriving Inhabited

/-- A comparison together with its proof. -/
structure Fact extends Cmp where
  /-- The proof of the comparison. -/
  pf : Expr
  deriving Inhabited

-- True in the result: LHS is the ≤ side. False for flipped notation (≥,>).
/-- Parses a natural number comparison, flipping `≥` and `>`; the Boolean is `false` when flipped.
-/
def cmp? (e : Expr) : Option (Cmp × Bool) := do
  let e := e.headBeta.consumeMData
  match_expr (meta := false) e with
  | LE.le α _ x y => check α; return (⟨x, y, .le⟩, true)
  | LT.lt α _ x y => check α; return (⟨x, y, .lt⟩, true)
  | GE.ge α _ y x => check α; return (⟨x, y, .le⟩, false)
  | GT.gt α _ y x => check α; return (⟨x, y, .lt⟩, false)
  | Nat.le x y => return (⟨x, y, .le⟩, true)
  | Nat.lt x y => return (⟨x, y, .lt⟩, true)
  | Eq α x y => check α; return (⟨x, y, .eq⟩, true)
  | _ => none
where
  check (α : Expr) := guard (α.headBeta.consumeMData.isConstOf ``Nat)

/-- The left side of a comparison if `left`, otherwise the right side. -/
def Cmp.side (c : Cmp) (left : Bool) := if left then c.x else c.y
/-- The side of a comparison opposite to the one bounded in direction `up`. -/
def Cmp.other (c : Cmp) (up : Bool) := c.side (!up)

/-- The fact with the two sides of an equality swapped. -/
def Fact.flipEq (f : Fact) : Fact :=
  { x := f.y, y := f.x, rel := .eq, pf := mkApp3 (mkConst ``eq_bwd) f.y f.x f.pf }

/-- The proof of `x ≤ y` obtained from the proof of a strict, non-strict or equality fact. -/
def Fact.le (f : Fact) : Expr :=
  match f.rel with
  | .lt => mkApp3 (mkConst ``Nat.le_of_lt) f.x f.y f.pf
  | .le => f.pf
  | .eq => mkApp3 (mkConst ``eq_le) f.x f.y f.pf

/-- The reflexivity proof for a natural number expression `x`. -/
def nrfl (x : Expr) := FM.reflOf ``Nat x

/-- The equality fact between `x` and `y` proved by reflexivity, oriented according to `up`. -/
def defFact (x y : Expr) (up : Bool) : Fact :=
  ⟨if up then ⟨x, y, .eq⟩ else ⟨y, x, .eq⟩, nrfl y⟩

/-- A rewriting hint for `oom`: a pattern from a comparison statement, with its type and proof. -/
structure Rule where
  /-- Whether the pattern is the left-hand side of the comparison. -/
  left : Bool
  /-- The pattern expression to be matched against a term. -/
  patt : Expr
  /-- Whether the relation of the rule is an equality. -/
  eqn : Bool
  /-- The statement of the rule, including its universally quantified binders. -/
  type : Expr
  /-- The proof term of the rule statement. -/
  proof : Expr
  /-- The universe parameter names of the rule, instantiated with fresh levels on application. -/
  uparams : List Name
  /-- The name of the global constant behind the rule, if there is one. -/
  globalName? : Option Name
  deriving Inhabited

/-- Builds a `Rule` from a natural number comparison statement and proof, rejecting variable-headed
patterns. -/
def mkRule (type proof : Expr) (us : List Name := []) (gn : Option Name := none) :
    MetaM Rule := do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  let some (cmp, left) := cmp? t | throwError "expected nat inequality or equality hint: {type}"
  let patt := cmp.side left
  if patt.getAppFn.isBVar then throwError "variable head in oom pattern: {type}"
  return ⟨left, patt, cmp.rel == .eq, type, proof, us, gn⟩

/-- The head name of an expression: its constant or free variable name, else anonymous. -/
def pattHead (e : Expr) :=
  e.getAppFn.constName?.getD
    (e.getAppFn.fvarId?.map FVarId.name |>.getD .anonymous)

/-- An entry for a rule set: either a comparison rule or a name to unfold. -/
inductive Entry
  | rule (r : Rule)
  | unfold (name : Name)
  deriving Inhabited

/-- A collection of comparison rules indexed by name, together with a set of names to unfold. -/
structure RuleSet where
  /-- The map from names to lists of comparison rules. -/
  rules : NameMap (List Rule) := {}
  /-- The set of names to be unfolded. -/
  unfoldNames : NameSet := {}
  deriving Inhabited

/-- Adds an entry to a rule set, either a comparison rule or a name to unfold. -/
def RuleSet.add (s : RuleSet) : Entry → RuleSet
  | .rule r => update r
  | .unfold n => { s with unfoldNames := s.unfoldNames.insert n }
where
  update r :=
    let h := pattHead r.patt
    { s with rules := s.rules.insert h (r :: (s.rules.find? h).getD []) }

/-- The environment extension storing the rules and unfolding names used by the `oom` tactic. -/
initialize ruleExt : SimpleScopedEnvExtension Entry RuleSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := RuleSet.add
  }

initialize registerBuiltinAttribute {
  name := `oom_hint
  descr := "inequality/equality hint for oom: trigger on LHS (use ≥ to trigger a lower bound);
    for definitions, allow unfolding at a nat head"
  add := fun name _ kind => do
    let info ← getConstInfo name
    if info.isDefinition then
      ruleExt.add (.unfold name) kind
    else
      let rule ← MetaM.run' do
        let ty ← (← normalizer).norm info.type
        mkRule ty (mkConst name (info.levelParams.map mkLevelParam)) info.levelParams (some name)
      ruleExt.add (.rule rule) kind
}

/-- Cheap rigid prefilter; avoids many unification attempts. -/
def plausible : Nat → Expr → Expr → Bool
  | 0, _, _ => true
  | n + 1, p, x =>
    if p == x || p.getAppFn.isBVar then true else
    let compatible :=
      match p.getAppFn, x.getAppFn with
      | .const a _, .const b _ => a == b
      | .fvar a, .fvar b => a == b
      | .lit a, .lit b => a == b
      | .forallE .., .forallE .. => true
      | .sort _, .sort _ => true
      | .lam .., _ | _, .lam .. => true
      | _, _ => false
    compatible && (p.isLambda || x.isLambda ||
      p.getAppNumArgs == x.getAppNumArgs &&
        (p.getAppArgs.zip x.getAppArgs).all fun (a, b) => plausible n a b)

/-- Tries to apply a rule to the expression `x` in direction `up`, returning a comparison fact. -/
def Rule.apply? (r : Rule) (n : Normalizer) (x : Expr) (up : Bool) :
    MetaM (Option Fact) := do
  unless (r.eqn || r.left == up) && plausible 4 r.patt x do return none
  if let some gn := r.globalName? then
    unless (← getEnv).contains gn do return none
  withNewMCtxDepth <| withReducibleAndInstances do
    let us ← r.uparams.mapM fun _ => mkFreshLevelMVar
    let inst (e : Expr) := if us.isEmpty then e else e.instantiateLevelParams r.uparams us
    let (xs, bi, t) ← forallMetaTelescope (inst r.type)
    let some (c, _) := cmp? t | return none
    unless ← isDefEq (c.side r.left) x do return none
    for p in xs, b in bi do
      if b.isInstImplicit && !(← p.mvarId!.isAssigned) then
        let .some v ← trySynthInstance (← instantiateMVars (← inferType p)) | return none
        unless ← isDefEq p v do return none
    let y ← instantiateMVars (c.other r.left)
    let pf ← instantiateMVars (mkAppN (inst r.proof) xs)
    if pf.hasMVar || y.hasMVar then return none
    let y ← n.norm y
    let f : Fact := ⟨if r.left then ⟨x, y, c.rel⟩ else ⟨y, x, c.rel⟩, pf⟩
    return some (if r.left == up then f else f.flipEq)

/-- The normalizer together with rules, ground comparison facts and active facts used by `oom`. -/
structure Hints extends Normalizer where
  /-- The set of comparison rules and unfolding names available. -/
  rules : RuleSet
  /-- Ground comparison facts, indexed by an expression together with a Boolean direction. -/
  ground : Std.HashMap (Expr × Bool) (List Fact) := {}
  /-- The array of comparison facts marked as active. -/
  active : Array Fact := #[]

/-- Inserts a ground fact into the hints, also indexing its flip for equalities, optionally marking
it active. -/
def Hints.insertGround (h : Hints) (f : Fact) (active : Bool) : Hints := Id.run do
  let mut ground := h.ground
  for g in if f.rel == .eq then [f, f.flipEq] else [f] do
    ground := add (g.x, true) g ground
    ground := add (g.y, false) g ground
  return { h with ground, active := if active then h.active.push f else h.active }
where
  add k v m := Std.HashMap.insert m k (v :: m.getD k [])

/-- Comparison edges x ≤ ... (if `up` is true; else ... ≤ x), possibly with a stronger
relation than ≤. Proofs included. -/
def Hints.edges (h : Hints) (x : Expr) (up : Bool) : MetaM (Array Fact) := do
  let mut out := (h.ground.getD (x, up) []).toArray
  let rs := (h.rules.rules.find? (pattHead x)).getD []
  for r in rs do
    if let some f ← r.apply? h.toNormalizer x up then out := out.push f
  let add y : MetaM _ := do
    return out.push (defFact x (← h.norm y) up)
  if let .fvar id := x.getAppFn then
    if let some v := (← id.getDecl).value? then
      return ← add (mkAppN (← instantiateMVars v) x.getAppArgs)
  if h.rules.unfoldNames.contains (pattHead x) then
    if let some y ← delta? x then return ← add y
  return out

/-- Builds the initial `Hints` from registered rules, local comparison hypotheses and extra proof
terms. -/
def mkHints (extra : Array Expr) (hyps : Bool := true) (active : Bool := false)
    (zetaDelta := false) : MetaM Hints := do
  let mut h : Hints := {
    toNormalizer := ← normalizer zetaDelta
    rules := ruleExt.getState (← getEnv)
  }
  if hyps then
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if let some (c, _) := cmp? (← instantiateMVars d.type) then
          let c := { c with x := ← h.norm c.x, y := ← h.norm c.y }
          h := h.insertGround ⟨c, d.toExpr⟩ active
  for pf in extra.reverse do
    let ty ← h.norm (← instantiateMVars (← inferType pf))
    if let some (c, _) := cmp? ty then h := h.insertGround ⟨c, pf⟩ true
    else h := { h with rules := h.rules.add (.rule (← mkRule ty pf)) }
  return h

end
end OAI.NumberTheory.HeckeWeil.Flats.Oom
