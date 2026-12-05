/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public meta import Lean.Meta.WHNF

/-!
# Attributes for the jet smoothness tactic

See `ExoticFourSphere.Yamabe.Manifolds.Jet.Basic` for documentation. This file is independent of
the geometric definitions; in particular, it need not change as
the tactic evolves.
-/

namespace ExoticFourSphere

public meta section

namespace Yamabe.Manifolds.Jet
open Lean Meta

/-- Marks a predicate supported by the jet tactic. -/
syntax (name := _root_.jetGoal) &"jet_goal" ppSpace ident (ppSpace num)? : attr
/-- Marks a definitional wrapper of a jet predicate. -/
syntax (name := _root_.jetAbbrev) &"jet_abbrev" : attr
/-- Adds a rule to the jet tactic. -/
syntax (name := _root_.jet) &"jet" (ppSpace prio)? : attr
/-- A rule to split at a function composition. -/
syntax (name := _root_.jetSplit) &"jet_split" ppSpace ident ppSpace ident (ppSpace num)? : attr

/-- Data for goal spec consisting of `fnIdx`, `arity`. -/
structure GoalSpec where
  /-- Fn idx of `GoalSpec`, of type `Nat`. -/
  fnIdx : Nat
  /-- Arity of `GoalSpec`, of type `Nat`. -/
  arity : Nat
  deriving Inhabited

/-- Discrimination key used for retrieval of jet rules.
Rigid head uses the full name; generic pattern uses `none`. -/
structure Key where
  /-- Pred of `Key`, of type `Name`. -/
  pred : Name
  /-- The head of `Key`, with type `Option Name := none`. -/
  head? : Option Name := none
  /-- The arity of `Key`, with type `Nat := 0`. -/
  arity : Nat := 0
  deriving Inhabited, BEq, Hashable

/-- Data for rule consisting of `name`, `key`, `priority`. -/
structure Rule where
  /-- Name of `Rule`, of type `Name`. -/
  name : Name
  /-- Key of `Rule`, of type `Key`. -/
  key : Key
  /-- Priority of `Rule`, of type `Nat`. -/
  priority : Nat
  deriving Inhabited

/-- Data for split rule consisting of `name`, `pred`, `innerIdx`, `outerIdx`, `outerPrefix`. -/
structure SplitRule where
  /-- Name of `SplitRule`, of type `Name`. -/
  name : Name
  /-- Pred of `SplitRule`, of type `Name`. -/
  pred : Name
  /-- Inner idx of `SplitRule`, of type `Nat`. -/
  innerIdx : Nat
  /-- Outer idx of `SplitRule`, of type `Nat`. -/
  outerIdx : Nat
  /-- Outer prefix of `SplitRule`, of type `Nat`. -/
  outerPrefix : Nat
  deriving Inhabited

/-- The entry with `goal`, `wrapper`, `rule`, `split`. -/
inductive Entry where
  | goal (pred : Name) (s : GoalSpec)
  | wrapper (pred : Name)
  | rule (r : Rule)
  | split (r : SplitRule)
  deriving Inhabited

/-- The registered declaration name of a jet tactic entry. -/
def Entry.name : Entry → Name
  | .goal n _ => n
  | .wrapper n => n
  | .rule r => r.name
  | .split r => r.name

/-- The data with `goals`, `wrappers`, `rules`, `splits`. -/
structure Data where
  /-- The goals of `Data`, with type `NameMap GoalSpec := {}`. -/
  goals : NameMap GoalSpec := {}
  /-- The wrappers of `Data`, with type `NameSet := {}`. -/
  wrappers : NameSet := {}
  /-- The rules of `Data`, with type `PHashMap Key (List Rule) := {}`. -/
  rules : PHashMap Key (List Rule) := {}
  /-- The splits of `Data`, with type `NameMap (List SplitRule) := {}`. -/
  splits : NameMap (List SplitRule) := {}
  deriving Inhabited

/-- The scoped registry of jet goals, wrapper names, inference rules, and splits. -/
initialize ext : SimpleScopedEnvExtension Entry Data ← registerSimpleScopedEnvExtension {
  initial := {}
  addEntry d e := match e with
    | .goal pred s => {d with goals := d.goals.insert pred s}
    | .wrapper pred => {d with wrappers := d.wrappers.insert pred}
    | .rule r => {d with rules := d.rules.insert r.key (r :: d.rules.findD r.key [])}
    | .split r => {d with splits := d.splits.insert r.pred (r :: d.splits.getD r.pred [])}
  exportEntry? _ e :=
    if isPrivateName e.name then ⟨none, none, some e⟩
    else .uniform (some e)
}

/-- Strip head annotations and beta/let. -/
def headNorm (e : Expr) : Expr :=
  go 500 e
where
  go : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e.getAppFn with
    | .lam .. => if e.isApp then go n e.headBeta else e
    | .mdata _ f => go n (mkAppN f e.getAppArgs)
    | .letE _ _ v b _ => go n (mkAppN (b.instantiate1 v) e.getAppArgs)
    | _ => e

/-- Expand `[jet_abbrev]` wrappers at the head.
Does not reduce under binders. -/
def unwrap (d : Data) (e : Expr) : MetaM Expr := go 100 e
where
  go : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | n + 1, e => do
    let e := headNorm e
    let some c := e.getAppFn.constName? | return e
    unless d.wrappers.contains c do return e
    let info ← getConstInfo c
    unless info.hasValue do
      throwError "jet: wrapper {c} must be exposed"
    go n (mkAppN (info.value!.instantiateLevelParams info.levelParams e.getAppFn.constLevels!)
      e.getAppArgs)

/-- Compute the conclusion and binder names. -/
def conclusion (d : Data) (ty : Expr) : MetaM (Expr × Array Name) :=
  go 1024 ty #[]
where
  go : Nat → Expr → Array Name → MetaM (Expr × Array Name)
  | 0, ty, ns => pure (ty,ns)
  | n + 1, ty, ns => do
    match ← unwrap d ty with
    | .forallE k _ body _ => go n body (ns.push k)
    | ty' => return (ty',ns)

/-- Body of the focused function in η-long form to `arity`. -/
def etaBody (fn : Expr) (arity : Nat) : Expr :=
  headNorm <| mkAppN (fn.liftLooseBVars 0 arity)
    (Array.ofFn (fun i : Fin arity => .bvar (arity - 1 - i.val)))

/-- Recognize a registered goal and extract its function argument. -/
def goal? (d : Data) (ty : Expr) : Option (Name × GoalSpec × Expr) := do
  let c ← ty.getAppFn.constName?
  let spec ← d.goals.get? c
  if spec.fnIdx < ty.getAppNumArgs then
    return (c, spec, ty.getArg! spec.fnIdx)
  else none

/-- Index a jet rule by its predicate, optional head constant, and argument count. -/
def key (pred : Name) (body : Expr) : Key :=
  match body.getAppFn with
  | .const name _ => ⟨pred, some name, body.getAppNumArgs⟩
  | _ => { pred }

private def binderIdx (names : Array Name) (nm : Name) : MetaM Nat := do
  let some i := names.findIdx? fun n => n.eraseMacroScopes == nm.eraseMacroScopes
    | throwError "jet: binder {nm} not found"
  return i

private def forDecl (name : Name) (kind : AttributeKind)
    (mk : Data → Expr → Array Name → MetaM Entry) : CoreM Unit :=
  MetaM.run' <| withExporting (isExporting := kind != .local && !isPrivateName name) do
    let info ← getConstInfo name
    let d := ext.getState (← getEnv)
    let (ty, names) ← conclusion d info.type
    ext.add (← mk d ty names) kind

initialize registerBuiltinAttribute {
  name := `jetGoal
  descr := "Marks a predicate supported by the jet tactic"
  applicationTime := .afterCompilation
  add name stx kind :=
    forDecl name kind fun _ _ names => do
      let `(attr| jet_goal $fn:ident $[$a:num]?) := stx | throwError "jet: unexpected syntax"
      return .goal name ⟨← binderIdx names fn.getId, a.map TSyntax.getNat |>.getD 1⟩
}

initialize registerBuiltinAttribute {
  name := `jetAbbrev
  descr := "Marks a definitional wrapper of a jet predicate"
  applicationTime := .afterCompilation
  add name _ kind := ext.add (.wrapper name) kind
}

initialize registerBuiltinAttribute {
  name := `jet
  descr := "Adds a rule to the jet tactic"
  applicationTime := .afterCompilation
  add name stx kind := do
    let priority ← getAttrParamOptPrio stx[1]
    forDecl name kind fun d ty _ => do
      let some (pred, spec, fn) := goal? d ty
        | throwError "jet: expected conclusion to be a [jet_goal] predicate"
      return .rule ⟨name, key pred (etaBody fn spec.arity), priority⟩
}

initialize registerBuiltinAttribute {
  name := `jetSplit
  descr := "A jet rule to split at a function composition"
  applicationTime := .afterCompilation
  add name stx kind :=
    forDecl name kind fun d ty names => do
      let `(attr| jet_split $g:ident $h:ident $[$a:num]?) := stx | throwError
        "jet: unexpected syntax"
      let some (pred,_,_) := goal? d ty
        | throwError "jet: expected conclusion to be a [jet_goal] predicate"
      return .split ⟨name, pred,
        ← binderIdx names g.getId, ← binderIdx names h.getId,
        a.map TSyntax.getNat |>.getD 0⟩
}

end Yamabe.Manifolds.Jet

end

end ExoticFourSphere
