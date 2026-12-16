/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.Calculus

/-! # Automation for semialgebraic definability

`sadef` proves `SA` goals by syntax-directed application of closure rules.
See later files for the rule library.

* Tag lemmas with `@[sadef]`, or `@[sadef 2000]` for earlier application.
  They are indexed by head symbol and arity of the function body; use
  `@[sadef const]` to index under "any constant function".
* Prefer lemmas in **compositional** form, e.g.
  `SA k f → SA k g → SA k (fun x : X => f x + g x)`.
* The tactic also uses **local hypotheses** of shape
  `∀ ..., SA k (fun x => ...)`. Keep them in the syntax needed (e.g.,
  set membership as `x ∈ s`, not `s x`).
* It can use these up to precomposition (e.g.
  `SA k (fun p => f p.1 p.2)` allows `SA k (fun x => f (g x) (h x))`).
  Likewise with tagged lemmas if the domain type is not a bare variable.
* May weaken coefficients from `∅` or into `Set.univ`.
* **Greedy**, no backtracking after selecting a matching rule. Non-SA
  premise goals must be solved by assumption or instance synthesis.
* Trace with `set_option trace.sadef true`; `trace.sadef.match` to also
  see immediate failures to match.
-/

public meta section

open Lean Meta

namespace OAI.NumberTheory.Transcendence.Geo.SA.Tac

initialize
  registerTraceClass `sadef
  registerTraceClass `sadef.match

/-! ## Syntax and rule index (also reusable in the effective tactic) -/

/-- A function eta-expanded one argument; body may mention bvar 0. -/
structure Fn where
  /-- The domain type of the function whose semialgebraicity is sought. -/
  dom : Expr
  /-- The codomain type of the function whose semialgebraicity is sought. -/
  cod : Expr
  /-- The body of the function expressed with one bound input variable. -/
  body : Expr
  deriving Inhabited

/-- Reconstruct the function as a lambda with the stored domain and body. -/
def Fn.lam (f : Fn) := mkLambda `x .default f.dom f.body

/-- Reduce beta redexes and local let bindings in the expression. -/
def betaZeta (e : Expr) : Expr :=
  recurse 1024 e
where
  recurse (fuel : Nat) (e : Expr) : Expr :=
    match fuel with
    | 0 => e
    | remaining + 1 => match e.getAppFn with
      | .letE _ _ v b _ => recurse remaining (mkAppN (b.instantiate1 v) e.getAppArgs)
      | .lam .. => if e.isApp then recurse remaining e.headBeta else e
      | .mdata _ f => recurse remaining (mkAppN f e.getAppArgs)
      | _ => e

/-- Construct a function view by applying the expression to a bound variable and reducing. -/
def mkFn (dom cod f : Expr) : Fn := ⟨dom, cod, betaZeta (mkApp f (.bvar 0))⟩

/-- Reduce the expression at its head until no further supported head reduction is available. -/
def headReduce (e : Expr) : Expr :=
  recurse 1024 e
where
  recurse (fuel : Nat) (e : Expr) : Expr :=
    match fuel with
    | 0 => e
    | remaining + 1 => Id.run do
      let e := betaZeta e
      let args := e.getAppArgs
      let red? := match e.getAppFn with
        | .const ``Prod.fst _ => args[2]?.map fun s => (``Prod.mk, 2, s, 3)
        | .const ``Prod.snd _ => args[2]?.map fun s => (``Prod.mk, 3, s, 3)
        | .const ``Subtype.val _ => args[2]?.map fun s => (``Subtype.mk, 2, s, 3)
        | .proj ``Prod i s => some (``Prod.mk, i+2, s, 0)
        | .proj ``Subtype i s => some (``Subtype.mk, i+2, s, 0)
        | _ => none
      let some (ctor,i,s,k) := red? | return e
      let s := recurse remaining s
      if s.isAppOf ctor then
        if let some v := s.getAppArgs[i]? then
          return recurse remaining (mkAppN v (args.extract k))
      return e

/-- Syntax simplification inside subterms that can depend on the input.
For example the last argument of `f x (i,x).1` is really constant. -/
def shrink (e : Expr) : CoreM Expr :=
  Core.transform e
    (pre := fun e => do
      let b := betaZeta e
      return if b.hasLooseBVars then .continue (some b) else .done (headReduce b))
    (post := fun e => do
      let b := headReduce e
      return if b == e then .done e else .visit b)

/-- Fold a kernel projection at the head, if there is an ordinary
projection function for it. -/
def normBody (dom body : Expr) : MetaM Expr := do
  let b ← shrink body
  let .proj n i s := b.getAppFn | return b
  let some info := getStructureInfo? (← getEnv) n | return b
  let some name := info.getProjFn? i | return b
  unless (← getEnv).contains name do return b
  withLocalDeclD `x dom fun x => do
    let sx := s.instantiate1 x
    let t ← whnfD (← inferType sx)
    unless t.isAppOf n do return b
    let new := mkApp (mkAppN (mkConst name t.getAppFn.constLevels!) t.getAppArgs) sx
    unless (← withDefault <| isDefEq (.proj n i sx) new) do return b
    return mkAppN (new.abstract #[x]) b.getAppArgs

/-- Normalize the body of the function without changing its domain or codomain. -/
def Fn.normalized (f : Fn) : MetaM Fn := do
  return { f with body := ← normBody f.dom f.body }

/-- The head-symbol or projection key for semialgebraic proof rules. -/
inductive Key where
  | sym (name : Name) (arity : Nat)
  | proj (name : Name) (field arity : Nat)
  | var (name : Name) (arity : Nat)
  | input (arity : Nat)
  | lam
  | all
  | anyConst
  | misc
  deriving Inhabited, BEq, Hashable

/-- Read the rule indexing key from the head of the function body. -/
def key (body : Expr) : Key :=
  match body.getAppFn with
  | .const n _ => .sym n body.getAppNumArgs
  | .proj n i _ => .proj n i body.getAppNumArgs
  | .fvar id => .var id.name body.getAppNumArgs
  | .bvar _ => .input body.getAppNumArgs
  | .lam .. => .lam
  | .forallE .. => .all
  | _ => .misc

/-- A reference to a semialgebraic proof rule with its priority and composition flag. -/
structure Rule (α : Type) where
  /-- The rule's proof reference. -/
  ref : α
  /-- The priority used to order rules for the same function key. -/
  prio : Nat
  /-- Whether the rule may be applied after decomposing the function into a composition. -/
  comp : Bool
  deriving Inhabited

/-- An indexed semialgebraicity proof rule recorded in the environment. -/
structure Entry where
  /-- The name of the rule database that owns the entry. -/
  db : Name
  /-- The function head key used to look up the rule. -/
  key : Key
  /-- The registered rule carrying the name of its declaration. -/
  rule : Rule Name
  deriving Inhabited

/-- The scope-aware rule table indexed by database name and function key. -/
abbrev RuleDB := Std.HashMap (Name × Key) (List (Rule Name))

/-- The environment extension storing the indexed semialgebraicity rules. -/
initialize ruleExt : SimpleScopedEnvExtension Entry RuleDB ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s e =>
      s.insert (e.db, e.key) (e.rule :: s.getD (e.db, e.key) [])
    exportEntry? := fun _ e =>
      if isPrivateName e.rule.ref then ⟨none, none, some e⟩
      else .uniform (some e)
  }

/-- Add a rule to a database based on target function. Input `Fn` is
parsed at free variables. -/
def addRule (db decl : Name) (prio : Nat) (anyConst comp : Bool) (kind : AttributeKind)
    (f : Fn) : AttrM Unit := do
  let k := if anyConst then Key.anyConst else key f.body
  if let .var .. := k then
    throwError "cannot index a variable-headed function. Use the 'const' modifier for constants."
  let comp := comp || !f.dom.consumeMData.isFVar
  ruleExt.add ⟨db,k,⟨decl,prio,comp⟩⟩ kind

/-- Get the registered rules that can be considered for the function body. -/
def rules (db : Name) (body : Expr) : CoreM (List (Rule Name)) := do
  let s := ruleExt.getState (← getEnv)
  let consts := if body.hasLooseBVars then [] else s.getD (db, Key.anyConst) []
  let rs := consts ++ s.getD (db,key body) []
  return rs.mergeSort fun a b => a.prio ≥ b.prio

/-- A function view together with the representation and coefficient data of a semialgebraicity
claim. -/
structure Shape extends Fn where
  /-- The universes at which the semialgebraic predicate is applied. -/
  levels : List Level
  /-- The coordinate instance expression for the domain. -/
  instX : Expr
  /-- The coordinate instance expression for the codomain. -/
  instY : Expr
  /-- The parameter giving the allowed real coefficients. -/
  coeff : Expr
  deriving Inhabited

/-- Reconstruct the type expressing semialgebraicity of the function. -/
def Shape.type (g : Shape) : Expr :=
  mkApp6 (mkConst ``SA g.levels) g.dom g.cod g.instX g.instY g.coeff g.lam

/-- Recognize the semialgebraic predicate and read its arguments into the proof search shape. -/
def shapeCore? (e : Expr) : Option Shape := do
  let .const name us := e.getAppFn | none
  guard (name == ``SA)
  let #[x,y,ix,iy,k,f] := e.getAppArgs | none
  some ⟨mkFn x y f, us, ix, iy, k⟩

/-- Normalize a goal enough to expose the semialgebraic predicate and read its arguments. -/
def shape (e : Expr) : MetaM Shape := do
  let some g := shapeCore? (← withReducible <| whnf e)
    | throwError "expected SA, got{indentExpr e}"
  return { g with toFn := ← g.toFn.normalized }

/-- Register a definition or theorem for the semialgebraicity proof search, with optional
composition and priority settings. -/
syntax (name := «sadef») "sadef" (&"const")? (&"comp")? (ppSpace prio)? : attr

initialize
  registerBuiltinAttribute {
    name := `«sadef»
    descr := "rule for sadef"
    add := fun decl stx kind => do
      let prio ← getAttrParamOptPrio stx[3]
      let info ← getConstInfo decl
      let g ← MetaM.run' <|
        forallTelescope info.type fun _ e => shape e
      addRule ``SA decl prio (!stx[1].getArgs.isEmpty) (!stx[2].getArgs.isEmpty) kind g.toFn
  }

/-! ## Generic matcher -/

/-- Require that the two expressions agree by definitional equality. -/
def agree (e f : Expr) : MetaM Unit := do
  unless ← isDefEq e f do failure

/-- Head-reduce function body a bit more. -/
def Fn.expand? (f : Fn) : MetaM (Option Expr) := withDefault do
  withLocalDeclD `x f.dom fun x => do
    let e := f.body.instantiate1 x
    let mut e' ← whnfCore e
    if e' == e then
      if let some e'' ← unfoldDefinition? e then
        e' ← whnfCore e''
    let b ← normBody f.dom (e'.abstract #[x])
    return if b == f.body then none else some b

/-- Peel a trailing constant argument for application fallback.
Rejects a dependent function type (for the function into a Pi-type). -/
def Fn.peel? (f : Fn) : MetaM (Option (Fn × Expr)) := do
  let .app b a := f.body | return none
  if a.hasLooseBVars then return none
  let t ← inferType (mkLambda `x .default f.dom b)
  let .forallE _ _ c _ := t | return none
  if c.hasLooseBVars then return none
  return some (⟨f.dom, c, b⟩, a)

/-- The ways a rule can match directly, through a composition, or through tuple decomposition.
-/
inductive Mode where
  | direct
  | compose
  | tuple

/-- The matching modes enabled for this rule. -/
def Rule.modes {α} (r : Rule α) : List Mode :=
  if r.comp then [.direct, .compose, .tuple] else [.direct]

/-- Build the tuple of arguments by decomposing the exposed product expressions. -/
def tuple (x y : Expr) : MetaM Expr :=
  recurse 1024 x y
where
  recurse (fuel : Nat) (x y : Expr) : MetaM Expr :=
    match fuel with
    | 0 => throwError "sadef: tuple depth exhausted"
    | remaining + 1 => do
      checkSystem "sadef"
      let t ← withReducible <| whnf y
      match t.getAppFn with
      | .const ``PUnit us => return mkConst ``PUnit.unit us
      | .const ``Prod us =>
        let #[l,r] := t.getAppArgs | failure
        return mkApp4 (mkConst ``Prod.mk us) l r (← recurse remaining x l) (← recurse remaining x r)
      | _ => return mkApp (← mkFreshExprMVar (← mkArrow x y)) (.bvar 0)

/-- Match a rule conclusion against the target.
Returns the precomposition function when applicable. -/
def matchFn (rule target : Fn) (mode : Mode) : MetaM (Option Expr) := do
  agree rule.cod target.cod
  if let .direct := mode then
    agree rule.dom target.dom
    agree rule.lam target.lam
    return none
  let arg ← match mode with
    | .tuple => tuple target.dom rule.dom
    | _ => do
      let m ← mkFreshExprMVar (← mkArrow target.dom rule.dom)
      pure (mkApp m (.bvar 0))
  agree (mkLambda `x .default target.dom (← shrink (rule.body.instantiate1 arg))) target.lam
  return some (mkLambda `x .default target.dom arg)

/-- Try to synthesize any unresolved instance arguments in the candidate rule. -/
def synthBinders (xs : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      agree x (← synthInstance (← instantiateMVars (← inferType x)))

/-- Try a candidate proof step while restoring the starting state on failure. -/
def attempt {α : Type} (label : MessageData) (a : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try
    let z ← a
    trace[sadef.match] "{label}: matched"
    return some z
  catch e =>
    s.restore
    trace[sadef.match] "{label}: {e.toMessageData}"
    return none

/-! ## SA tactic -/

/-- The index of local semialgebraicity hypotheses by function head. -/
abbrev Locals := Std.HashMap Key (List Expr)

/-- Record a usable local semialgebraic fact in the local rule index. -/
def addLocal (ls : Locals) (x : Expr) : MetaM Locals := do
  let t ← instantiateMVars (← inferType x)
  let head := (betaZeta t.getForallBody).getAppFn.constName?
  unless head == some ``SA || head == some ``SA.Const do return ls
  let k ← forallTelescope t fun _ t => return key (← shape t).body
  return ls.insert k (x :: ls.getD k [])

/-- Collect the usable local semialgebraicity facts from the proof context. -/
def getLocals : MetaM Locals := do
  let mut ls := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      ls ← addLocal ls d.toExpr
  return ls

/-- A proof expression assembled by a rule together with its remaining goals. -/
structure Step where
  /-- The intermediate expression solving the goal if the new metavariables are discharged. -/
  proof : Expr
  /-- The unresolved proof metavariables produced by the rule. -/
  goals : Array MVarId
  deriving Inhabited

/-- Verify and assign the proof expression to an unresolved metavariable. -/
def assignProof (m : MVarId) (p : Expr) : MetaM Unit := do
  if (← m.isAssigned) || (← m.isDelayedAssigned) then failure
  unless ← m.checkedAssign p do failure

/-- Collect the new proof metavariables in the candidate proof and record them as a step. -/
def collectGoals (saved : MetavarContext) (proof : Expr) : MetaM Step := do
  let mut gs := #[]
  let lctx ← getLCtx
  for m in ← getMVars proof do
    if saved.decls.contains m || (← m.isAssigned) then continue
    if ← m.isDelayedAssigned then failure
    unless (← m.getDecl).lctx.getFVarIds == lctx.getFVarIds do failure
    let t ← instantiateMVars (← m.getType)
    unless ← isProp t do failure
    let isSA ← forallTelescope t fun _ t => do
      return (shapeCore? (← withReducible <| whnf t)).isSome
    if isSA then
      gs := gs.push m
    else
      let some id ← findLocalDeclWithType? t | failure
      assignProof m (.fvar id)
  return ⟨proof, gs⟩

/-- Saturate combinator with final arguments, inferring the initial
ones from types of these arguments. -/
def applyLast (name : Name) (args : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels name
  let (xs,bis,_) ← forallMetaTelescope (← inferType c)
  let n := xs.size - args.size
  for x in xs.extract n, a in args do
    agree (← inferType x) (← inferType a)
    agree x a
  synthBinders xs bis
  return mkAppN c xs

/-- Specialize an indexed rule to the target, leaving its unsolved premises as subgoals. -/
def tryRule (goal : Shape) (target : Fn) (args : List Expr)
    (ref : Expr) (mode : Mode) : MetaM Step := do
  let saved ← getMCtx
  let (xs,bis,t) ← forallMetaTelescope (← inferType ref)
  let r ← shape t
  let pre? ← matchFn r.toFn target mode
  if pre?.isNone then agree r.instX goal.instX
  if args.isEmpty then agree r.instY goal.instY
  let sameCoeff ← isDefEq r.coeff goal.coeff
  synthBinders xs bis
  let mut p := mkAppN ref xs
  unless sameCoeff do
    p ← (applyLast ``SA.of_empty #[p]) <|> (applyLast ``SA.to_univ #[p])
  if let some pre := pre? then
    let [u,_] := goal.levels | failure
    let [v,_] := r.levels | failure
    let t' := mkApp6 (mkConst ``SA [u,v]) goal.dom r.dom goal.instX r.instX goal.coeff pre
    p ← applyLast ``SA.comp #[p, ← mkFreshExprMVar t']
  for a in args do
    p ← applyLast ``SA.app #[p,a]
  -- In the easy case (no combinators), matching already checked all the
  -- arguments of the SA conclusion.
  unless pre?.isNone && sameCoeff && args.isEmpty do
    agree (← inferType p) goal.type
  collectGoals saved p

/-- Try the local and registered rules to obtain a proof step for the target. -/
def step? (ls : Locals) (goal : Shape) (target : Fn) (args : List Expr) :
    MetaM (Option Step) :=
  recurse 1024 ls goal target args
where
  recurse (fuel : Nat) (ls : Locals)
    (goal : Shape) (target : Fn) (args : List Expr) : MetaM (Option Step) :=
    match fuel with
    | 0 => pure none
    | remaining + 1 => do
      checkSystem "sadef"
      for ref in ls.getD (key target.body) [] do
        for mode in [Mode.direct, .compose, .tuple] do
          if let some s ← attempt m!"{ref}" (tryRule goal target args ref mode) then
            trace[sadef] "using {ref}"
            return some s
      for r in ← rules ``SA target.body do
        for mode in r.modes do
          if let some s ← attempt m!"{r.ref}" (do
              let ref ← mkConstWithFreshMVarLevels r.ref
              tryRule goal target args ref mode) then
            trace[sadef] "using {r.ref}"
            return some s
      if let some (target',a) ← target.peel? then
        recurse remaining ls goal target' (a::args)
      else return none

/-- A cache of successful proofs and failed attempts keyed by goal expression. -/
abbrev Cache := Std.HashMap Expr (Option Expr)
/-- The semialgebraicity proof-search monad with a cache over Lean's metaprogramming monad. -/
abbrev M := StateT Cache MetaM

/-- Run a recursive proof-search action with increased recursion depth. -/
def inc (x : M Expr) : M Expr := fun s => withIncRecDepth (x s)

/-- Prove the normalized semialgebraicity goal by recursively solving the conditions of matching
rules. -/
def prove (ls : Locals) (t : Expr) (unfolds := 0) (orig := t) : M Expr :=
  recurse 1024 ls t unfolds orig
where
  recurse (fuel : Nat) (ls : Locals) (t : Expr) (unfolds : Nat := 0) (orig : Expr := t) : M Expr :=
    match fuel with
    | 0 => throwError "sadef: proof search depth exhausted"
    | remaining + 1 => inc do
        let t ← instantiateMVars t
        if let some result := (← get).get? t then
          if let some p := result then return p
          throwError "sadef: loop on{indentExpr t}"
        checkSystem "sadef"
        modify (·.insert t none)
        let p ← withTraceNode `sadef (fun _ => pure m!"goal {t}") do
          if t.isForall then
            let saved ← get
            let p ← forallTelescope t fun xs t => do
              let ls' ← xs.foldlM (init := ls) fun l x => addLocal l x
              mkLambdaFVars xs (← recurse remaining ls' t)
            set saved
            return p
          let g ← shape t
          if let some s ← step? ls g g.toFn [] then
            for m in s.goals do
              unless ← m.isAssigned do
                let p ← recurse remaining ls (← m.getType)
                assignProof m (← instantiateMVars p)
            return ← instantiateMVars s.proof
          if unfolds < 32 then
            if let some body ← g.expand? then
              trace[sadef] "unfold"
              let g := {g with body}
              return ← recurse remaining ls g.type (unfolds + 1) orig
          throwError "sadef: no rule applies to{indentExpr orig}\nUse trace.sadef for diagnostics."
        modify (·.insert t (some p))
        return p

open Elab Tactic in
/-- Solve an `SA` goal with closure lemmas. Greedy. Uses local hypotheses,
including up to precomposition. See `OAI.NumberTheory.Transcendence.Geo.SA.Tactic` module. -/
elab "sadef" : tactic =>
  liftMetaTactic fun m => m.withContext do
    let t ← m.getType
    let p ← withReducibleAndInstances <| do
      (prove (← getLocals) t).run' {}
    agree (← inferType p) t
    assignProof m p
    return []

end OAI.NumberTheory.Transcendence.Geo.SA.Tac
