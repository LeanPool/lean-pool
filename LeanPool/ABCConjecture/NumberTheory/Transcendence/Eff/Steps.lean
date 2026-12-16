/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Program
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Change
public meta import Lean.Meta.ExprDefEq

/-!
# The eff tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `Solves A (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

/-! ### Builder lemmas -/

open EProg

universe u

theorem liftEv (s : EEnv) (t : EToken) (e : EProg) (A : ETask)
    (h : Solves A (e.run s)) : Solves A (e.lift.run (envMore s t)) :=
  h

theorem applyEv (s : EEnv) (e f : EProg) (A B : ETask)
    (he : Solves (A ⟶ₑ B) (e.run s)) (hf : Solves A (f.run s)) :
    Solves B ((e.app f).run s) :=
  he (f.arg s) hf

theorem firstEv (s : EEnv) (e : EProg) (A B : ETask)
    (h : Solves (A ∧ₑ B) (e.run s)) : Solves A (e.first.run s) :=
  h.1

theorem secondEv (s : EEnv) (e : EProg) (A B : ETask)
    (h : Solves (A ∧ₑ B) (e.run s)) : Solves B (e.second.run s) :=
  h.2


theorem ensureEv (s : EEnv) (e : EProg) (p : Prop) (A : ETask)
    (h : Solves A (e.run s)) (hp : p) : Solves (ensureE p A) (e.run s) :=
  ⟨hp, h⟩

theorem someEv (s : EEnv) (e : EProg) (α : Sort u) (A : α → ETask)
    (x : α) (h : Solves (A x) (e.run s)) : Solves (eSome A) (e.run s) :=
  ⟨x, h⟩

theorem trueEv (s : EEnv) (p : Prop) (h : p) :
    Solves (getE p) ((constNat 1).run s) := by
  rw [getE_true h]
  exact solveNum ..

theorem falseEv (s : EEnv) (p : Prop) (h : ¬ p) :
    Solves (getE p) ((constNat 0).run s) := by
  rw [getE_false h]
  exact solveNum ..

theorem abortEv (s : EEnv) (A : ETask) (h : False) : Solves A (dummy.run s) :=
  h.elim

/-! ### Expression builders -/

open Lean Meta

meta section

/-- Construct an expression for the task representing the value at the given universe and
instance. -/
def mkGetE (u : Level) (α inst x : Expr) : Expr :=
  mkApp3 (mkConst ``getE [u]) α inst x

/-- Construct the decision task for a proposition. -/
def mkGetProp (p : Expr) : Expr :=
  mkGetE (.succ .zero) (mkSort 0) (mkConst ``repProp) p

/-- Construct the claim that a program solves a task in the given environment. -/
def mkRuns (s e A : Expr) : Expr :=
  mkApp3 (mkConst ``Runs) s e A

/-- A program expression together with an expression certifying a solution. -/
structure Evidence where
  /-- The program whose execution produces the candidate result. -/
  prog : Expr
  /-- The proof expression that its result meets the task criterion. -/
  proof : Expr
  deriving Inhabited

namespace Evidence

/-- Recover the program and the solution proof from a run certificate. -/
def ofRuns (s e A h : Expr) : Evidence :=
  ⟨e, mkApp4 (mkConst ``Runs.unwrap) s e A h⟩

/-- Choose a program and its solution proof from evidence that the task is solvable. -/
def ofCan (s A h : Expr) : Evidence :=
  ⟨mkApp2 (mkConst ``Can.prog) A h,
   mkApp3 (mkConst ``Can.solves) A h s⟩

/-- Package the program's solution proof as a run certificate. -/
def toRuns (ev : Evidence) (s A : Expr) : Expr :=
  mkApp4 (mkConst ``Runs.wrap) s ev.prog A ev.proof

/-- Lift the program and its proof across one environment extension. -/
def weaken (ev : Evidence) (s t A : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.lift) ev.prog,
   mkApp5 (mkConst ``liftEv) s t ev.prog A ev.proof⟩

/-- Lift evidence along all the environment extensions if the original environment is an
ancestor. -/
def weakenTo? (ev : Evidence) (s s' A : Expr) : Option Evidence :=
  if s == s' then some ev
  else
    match s' with
    | .app (.app (.const name _) parent) extension =>
      if name == ``envMore then
        (weakenTo? ev s parent A).map fun w => w.weaken parent extension A
      else none
    | _ => none
termination_by structural s'

/-- Specialize evidence for a uniform task at the given ordinary argument. -/
def spec (ev : Evidence) (x : Expr) : Evidence :=
  ⟨ev.prog, mkApp ev.proof x⟩

/-- Apply an effective arrow to evidence for its input task. -/
def apply (ev : Evidence) (s A B : Expr) (arg : Evidence) : Evidence :=
  ⟨mkApp2 (mkConst ``EProg.app) ev.prog arg.prog,
   mkApp7 (mkConst ``applyEv) s ev.prog arg.prog A B ev.proof arg.proof⟩


/-- Abstract an ordinary input from the proof while keeping the program independent of it. -/
def allIntro (ev : Evidence) (x : Expr) : MetaM Evidence := do
  return ⟨ev.prog, ← mkLambdaFVars #[x] ev.proof⟩

/-- Construct the program and proof for an effective arrow from the body under a new input
token. -/
def arrowIntro (ev : Evidence) (s A B t h : Expr) : MetaM Evidence := do
  let body ← mkLambdaFVars #[t, h] ev.proof
  return ⟨mkApp (mkConst ``EProg.lam) ev.prog,
          mkApp5 (mkConst ``solveArrow) s ev.prog A B body⟩

/-- Pair two solutions as evidence for the conjunction of effective tasks. -/
def pair (s A B : Expr) (a b : Evidence) : Evidence :=
  ⟨mkApp2 (mkConst ``EProg.pair) a.prog b.prog,
   mkApp7 (mkConst ``solveBoth) s a.prog b.prog A B a.proof b.proof⟩

/-- Extract the solution of the first component of a conjunction. -/
def fst (ev : Evidence) (s A B : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.first) ev.prog,
   mkApp5 (mkConst ``firstEv) s ev.prog A B ev.proof⟩

/-- Extract the solution of the second component of a conjunction. -/
def snd (ev : Evidence) (s A B : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.second) ev.prog,
   mkApp5 (mkConst ``secondEv) s ev.prog A B ev.proof⟩

/-- Attach a proof of the promised side condition to the effective solution. -/
def ensure (ev : Evidence) (s p A hp : Expr) : Evidence :=
  ⟨ev.prog, mkApp6 (mkConst ``ensureEv) s ev.prog p A ev.proof hp⟩

/-- Forget the side condition and retain the original effective solution. -/
def unensure (ev : Evidence) : Evidence :=
  ⟨ev.prog, .proj ``And 1 ev.proof⟩

/-- Use the chosen witness and its solution as evidence for an existential effective task. -/
def someIntro (ev : Evidence) (s : Expr) (u : Level) (α A x : Expr) : Evidence :=
  ⟨ev.prog, mkApp6 (mkConst ``someEv [u]) s ev.prog α A x ev.proof⟩

/-- Use a constant program returning the given natural number. -/
def num (s n : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.constNat) n, mkApp2 (mkConst ``solveNum) s n⟩

/-- Return the true answer for a decision task using a proof of the proposition. -/
def ofTrue (s p h : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.constNat) (mkNatLit 1), mkApp3 (mkConst ``trueEv) s p h⟩

/-- Return the false answer for a decision task using a proof of its negation. -/
def ofFalse (s p h : Expr) : Evidence :=
  ⟨mkApp (mkConst ``EProg.constNat) (mkNatLit 0), mkApp3 (mkConst ``falseEv) s p h⟩

/-- Use a dummy program for a task satisfied by every result. -/
def idle : Evidence :=
  ⟨mkConst ``EProg.dummy, mkConst ``True.intro⟩

/-- Use a contradiction in the current context to complete the task. -/
def abort (s A h : Expr) : Evidence :=
  ⟨mkConst ``EProg.dummy, mkApp3 (mkConst ``abortEv) s A h⟩

/-- Positive and negative arguments should have proofs abstracted over their hypotheses. -/
def branch (s p A : Expr) (test pos neg : Evidence) : Evidence :=
  ⟨mkApp3 (mkConst ``EProg.branch) test.prog pos.prog neg.prog,
   mkApp9 (mkConst ``solveCases) s test.prog pos.prog neg.prog p A test.proof pos.proof neg.proof⟩


/-- Can the program expression pass through the uniformity boundary `slot`?
If yes, replace it by (e.g.) a let-expanded version valid in that context. -/
def uniform? (ev : Evidence) (slot : MVarId) : MetaM (Option Evidence) :=
  withConfig (fun cfg => {cfg with ctxApprox := false}) do
    let some prog ← checkAssignment slot #[] (← instantiateMVars ev.prog) | return none
    return some {ev with prog}

end Evidence


/-! ### Viewing tasks -/

/-- A binder task, displayed as a type `α` and a body family `k`. -/
structure Scope where
  /-- The universe level of the dependent task binder. -/
  u : Level
  /-- The type of the bound variable of the task. -/
  α : Expr
  /-- The expression for the family of tasks depending on the binder. -/
  k : Expr
  deriving Inhabited

/-- Use the binder name in the lambda when present, with a default otherwise. -/
def Scope.name (s : Scope) : Name :=
  if s.k.isLambda then s.k.bindingName! else `x

/-- The binder information carried by the scope's lambda expression. -/
def Scope.bi (s : Scope) : BinderInfo :=
  if s.k.isLambda then s.k.binderInfo else .default

/-- Apply the task family to an argument and reduce the leading beta redex. -/
def Scope.atArg (s : Scope) (x : Expr) : Expr := (mkApp s.k x).headBeta

/-- The recognized outer constructors of a normalized effective task. -/
inductive Form where
  | all (body : Scope) (input : Bool) -- Scope always includes the arrow
  | arrow (A B : Expr)
  | both (A B : Expr)
  | some (body : Scope) (find : Bool) -- Scope always includes the ensure
  | ensure (p A : Expr)
  | idle
  | atom
  deriving Inhabited

/-- Builtin representation, if any, recognized without delta
beyond reducible. -/
def builtinRep? (inst : Expr) : MetaM (Option Expr) :=
  recurse 1024 inst
where
  recurse (fuel : Nat) (inst : Expr) : MetaM (Option Expr) :=
    match fuel with
    | 0 => pure none
    | remaining + 1 => withReducible do
      let inst ← whnfCore inst
      let .const n _ := inst.getAppFn | return none
      if n == ``repFun || n == ``repTask || n == ``repProof ||
          n == ``repNat || n == ``repProp then
        return some inst
      else if let some t ← unfoldDefinition? inst then
        withIncRecDepth <| recurse remaining t
      else return none

/-- Light normalization; removes repTask. -/
def normalize (A : Expr) : MetaM Expr :=
  recurse 1024 A
where
  recurse (fuel : Nat) (A : Expr) : MetaM Expr :=
    match fuel with
    | 0 => throwError "eff: normalization depth exhausted"
    | remaining + 1 => withDefault do
      let A ← whnfCore A
      if A.isAppOfArity ``getE 3 then
        let inst := A.appFn!.appArg!.headBeta
        if (← builtinRep? inst).any (·.isConstOf ``repTask) then
          withIncRecDepth <| recurse remaining A.appArg!
        else
          return mkApp3 A.getAppFn (A.getArg! 0).headBeta inst A.appArg!.headBeta
      else return A

/-- Rewrite an effective input binder into a scope with an arrow from the representation task.
-/
def inputScope (u : Level) (α inst k : Expr) : Scope :=
  let x := mkBVar 0
  let s := { u, α, k := k.consumeMData : Scope }
  let b := mkApp2 (mkConst ``eArrow) (mkGetE u α inst x) (s.atArg x)
  { s with k := mkLambda s.name s.bi α b }

/-- Rewrite the witness binder into a scope requiring the representation and the requested
property. -/
def findScope (u : Level) (α inst k : Expr) : Scope :=
  let x := mkBVar 0
  let s := { u, α, k := k.consumeMData : Scope }
  let b := mkApp2 (mkConst ``ensureE) (s.atArg x) (mkGetE u α inst x)
  { s with k := mkLambda s.name s.bi α b }

/-- Build an input scope from a repFun instance and a function. -/
def funScope (inst f : Expr) : Scope :=
  let us := inst.getAppFn.constLevels!
  let u := us.head!
  let v := us[1]!
  let α := inst.getArg! 0
  let β := inst.getArg! 1
  let i := inst.getArg! 2
  let j := inst.getArg! 3
  let x := mkBVar 0
  let b := mkGetE (.succ v) (mkApp β x).headBeta (mkApp j x).headBeta (mkApp f x).headBeta
  inputScope u α i (mkLambda `x .default α b)

/-- Inspect a normalized task, without further unfolding (except
repProof, repFun). -/
def form (A : Expr) : MetaM Form := do
  if A.isAppOfArity ``getE 3 then
    if let some inst ← builtinRep? (A.getArg! 1) then
      if inst.isAppOfArity ``repFun 4 then
        return .all (funScope inst A.appArg!) true
      if inst.isAppOfArity ``repProof 1 then
        return .idle
    return .atom
  else if A.isAppOfArity ``eAll 2 then
    return .all ⟨A.getAppFn.constLevels!.head!, A.getArg! 0, A.appArg!.consumeMData⟩ false
  else if A.isAppOfArity ``eArrow 2 then
    return .arrow (A.getArg! 0) A.appArg!
  else if A.isAppOfArity ``eInput 3 then
    return .all (inputScope A.getAppFn.constLevels!.head! (A.getArg! 0)
      (A.getArg! 1) A.appArg!) true
  else if A.isAppOfArity ``eBoth 2 then
    return .both (A.getArg! 0) A.appArg!
  else if A.isAppOfArity ``eSome 2 then
    return .some ⟨A.getAppFn.constLevels!.head!, A.getArg! 0, A.appArg!.consumeMData⟩ false
  else if A.isAppOfArity ``ensureE 2 then
    return .ensure (A.getArg! 0) A.appArg!
  else if A.isAppOfArity ``eFind 3 then
    return .some (findScope A.getAppFn.constLevels!.head! (A.getArg! 0)
      (A.getArg! 1) A.appArg!) true
  else if A.isConstOf ``idleE then return .idle
  else return .atom

/-- Unfold an atom one step (result not normalized). Optionally allow
going through representation instances. -/
def expand? (A : Expr) (reps : Bool := false) : MetaM (Option Expr) := withDefault do
  if A.isAppOf ``semi then return none
  if !reps && A.isAppOf ``getE then return none
  unfoldDefinition? A

/-- Head form, unfolding aliases as needed to see constructors. For
explicit construction/destructuring tactics. -/
def view (A : Expr) : MetaM Form :=
  recurse 1024 A
where
  recurse (fuel : Nat) (A : Expr) : MetaM Form :=
    match fuel with
    | 0 => throwError "eff: task view depth exhausted"
    | remaining + 1 => do
      let A ← normalize A
      let f ← form A
      if let .atom := f then
        if let some B ← expand? A true then withIncRecDepth <| recurse remaining B
        else return .atom
      else return f

/-! ### Interface to goals and hypotheses -/

/-- An effective assertion of solvability or of a particular successful program run. -/
inductive Claim where
  | can (task : Expr)
  | runs (env prog task : Expr)
  deriving Inhabited

/-- Read the underlying effective task from a claim. -/
def Claim.task : Claim → Expr
  | .can a | .runs _ _ a => a

/-- Recover evidence for a claim in the requested environment, if the environments are
compatible. -/
def Claim.evidence? (c : Claim) (s proof : Expr) : Option Evidence :=
  match c with
  | .can a => some (.ofCan s a proof)
  | .runs t e a => (Evidence.ofRuns t e a proof).weakenTo? t s a

/-- Recognize the head of a claim without unfolding definitions. -/
def claim? (ty : Expr) : Option Claim :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Runs 3 then
    some (.runs (ty.getArg! 0) (ty.getArg! 1) ty.appArg!)
  else if ty.isAppOfArity ``Can 1 then
    some (.can ty.appArg!)
  else if ty.isAppOfArity ``Eff 3 then
    some (.can (mkGetE ty.getAppFn.constLevels!.head!
      (ty.getArg! 0) (ty.getArg! 1) ty.appArg!))
  else none

/-- Reduce definitions at the head until an effective claim can be recognized. -/
def reduceClaim? (ty : Expr) : MetaM (Option Claim) :=
  recurse 1024 ty
where
  recurse (fuel : Nat) (ty : Expr) : MetaM (Option Claim) :=
    match fuel with
    | 0 => pure none
    | remaining + 1 => withDefault do
      let ty ← whnfCore ty
      if let some c := claim? ty then return some c
      if let some ty ← unfoldDefinition? ty then withIncRecDepth <| recurse remaining ty
      else return none

/-- A `Runs` goal. -/
structure Hole where
  /-- The proof metavariable asserting that the current program solves the task. -/
  goal : MVarId
  /-- The expression for the current effective environment. -/
  env : Expr
  /-- The metavariable to be assigned the solution program. -/
  slot : MVarId
  /-- The task that the program must solve. -/
  task : Expr
  deriving Inhabited

/-- Create a synthetic opaque metavariable for a solution program. -/
def mkSlot : MetaM MVarId := do
  return (← mkFreshExprSyntheticOpaqueMVar (mkConst ``EProg)).mvarId!


/-- Create a goal requiring the given program slot to solve the task in the environment. -/
def mkHole (env : Expr) (slot : MVarId) (task : Expr) (tag : Name) : MetaM Hole := do
  let g ← mkFreshExprSyntheticOpaqueMVar (mkRuns env (mkMVar slot) task) tag
  return ⟨g.mvarId!, env, slot, task⟩

/-- Reject a goal or program metavariable when it already has an assignment. -/
def checkOpen (m : MVarId) : MetaM Unit := do
  if ← m.isAssignedOrDelayedAssigned then
    throwError "already assigned (each eff goal needs a unique program slot; \
      to branch use eff_cases)"
  unless ← m.isAssignable do
    throwError "cannot assign (temporary metavariable context?)"

/-- Check that a proof has the goal's type and assign the proof metavariable. -/
def setProof (g : MVarId) (pf : Expr) : MetaM Unit := g.withContext do
  checkOpen g
  -- Check even though it should be type-correct by construction.
  unless ← isDefEqD (← inferType pf) (← g.getType) do
    throwError "unexpected eff tactic proof type"
  checkOpen g
  unless ← g.checkedAssign pf do
    throwError "scope/dependency error assigning eff proof"

/-- Interpret an existing goal as an effective proof state with a program slot. -/
def asHole (goal : MVarId) : MetaM Hole := goal.withContext do
  checkOpen goal
  let ty ← instantiateMVars (← goal.getType)
  let some c ← reduceClaim? ty | throwError "expected Can, Eff or Runs goal"
  match c with
  | .can A =>
    let env := mkConst ``envNil
    let slot ← mkSlot
    let hole ← mkHole env slot A (← goal.getTag)
    setProof goal (mkApp4 (mkConst ``Runs.can) env (mkMVar slot) A (mkMVar hole.goal))
    return hole
  | .runs env prog A =>
    let .mvar slot := prog.headBeta.consumeMData
      | throwError "expected fresh program hole; did you modify the outer \
          context or branch without eff_cases?"
    checkOpen slot
    unless (← slot.getDecl).lctx.isSubPrefixOf (← getLCtx) do
      throwError "eff outer context changed"
    unless ← isDefEqD (← slot.getType) (mkConst ``EProg) do
      throwError "expected EProg hole"
    return ⟨goal, env, slot, A⟩

namespace Hole

/-- Use a hole's program and proof metavariables as evidence in the surrounding construction. -/
def evidence (hole : Hole) : Evidence :=
  .ofRuns hole.env (mkMVar hole.slot) hole.task (mkMVar hole.goal)

/-- Fill a goal with the evidence, in its context. -/
def assign (hole : Hole) (ev : Evidence) : MetaM Unit := hole.goal.withContext do
  unless ← isDefEqD (← inferType ev.prog) (← hole.slot.getType) do
    throwError "unexpected program type"
  checkOpen hole.slot
  let prog ← instantiateMVars ev.prog
  unless ← withConfig (fun cfg => {cfg with ctxApprox := false}) (hole.slot.checkedAssign prog) do
    throwError "scope/dependency error assigning program (check uniformity! \
      E.g. if using Can or Eff lemma, make sure lemma arguments depend only \
      on outer context; itself should be stated using ALL)"
  setProof hole.goal <| ev.toRuns hole.env hole.task

/-- Create a new effective goal in the given environment, with a program slot scoped like the
original one. -/
def new (hole : Hole) (task : Expr) (env : Expr := hole.env) : MetaM Hole :=
  return ← mkHole env (← hole.slot.withContext mkSlot) task (← hole.goal.getTag)

/-- Create an ordinary proof goal in the context of the effective goal. -/
def newProof (hole : Hole) (prop : Expr) : MetaM Expr :=
  return ← mkFreshExprSyntheticOpaqueMVar prop (← hole.goal.getTag)

end Hole


/-- Extend by arrow hypothesis (token and Runs). -/
def withArrow {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m]
    {α : Type} (s A : Expr) (name : Name)
    (k : (env token hyp : Expr) → m α) : m α := do
  withLocalDeclD (← (mkFreshUserName `token : MetaM Name)) (mkConst ``EToken) fun token => do
    let env := mkApp2 (mkConst ``envMore) s token
    withLocalDeclD name (mkRuns env (mkConst ``EProg.here) A) (k env token)

end

end OAI.NumberTheory.Transcendence.Effective.Tactic

/-! # Individual steps for eff manual proofs -/


namespace OAI.NumberTheory.Transcendence.Effective.Tactic

universe u

theorem unpackSome (s : EEnv) (e : EProg) (C : Prop) (α : Sort u) (A : α → ETask)
    (k : ∀ x, Runs s e (A x) → C) : Runs s e (eSome A) → C :=
  fun h => Exists.elim h.unwrap fun x hx => k x (.wrap hx)

theorem unpackEnsure (s : EEnv) (e : EProg) (C p : Prop) (A : ETask)
    (k : p → Runs s e A → C) : Runs s e (ensureE p A) → C :=
  fun h => k h.unwrap.1 (.wrap h.unwrap.2)

theorem viaVal (s : EEnv) (e : EProg) (α : Sort u) [ERep α] (x y : α)
    (h : Runs s e (getE y)) (eq : y = x) : Runs s e (getE x) :=
  eq ▸ h

open Lean Meta Elab Lean.Elab.Tactic

meta section

/-- Run a tactic on an effective proof state and replace the main goal with its remaining goals.
-/
def holeTactic (f : Hole → TacticM (List MVarId)) : TacticM Unit := do
  let hole ← asHole (← getMainGoal)
  replaceMainGoal [hole.goal]
  let gs ← hole.goal.withContext (f hole)
  replaceMainGoal gs

/-- An optional user name and a fallback hint for introducing a local variable. -/
structure Binder where
  /-- The syntax of the user-supplied identifier when present. -/
  id? : Option Syntax := none
  /-- The name hint used to generate a fresh local identifier. -/
  hint : Name := `h

/-- Read the explicit binder name or generate a fresh name from its hint. -/
def Binder.name (b : Binder) : TacticM Name := do
  if let some id := b.id? then return id.getId
  mkFreshUserName b.hint

/-- Record editor information linking a user identifier to the introduced local variable. -/
def Binder.fvar (b : Binder) (x : Expr) : TacticM Unit := do
  if let some id := b.id? then Term.addLocalVarInfo id x


/-- Run a continuation with an appropriately named new local variable. -/
def Binder.withVar {α : Type} (b : Binder) (type : Expr) (k : Expr → TacticM α)
    (bi : BinderInfo := .default) : TacticM α := do
  withLocalDecl (← b.name) bi type fun x => do
    b.fvar x
    k x

/-- Read a binder identifier or use the default binder for a placeholder. -/
def readBinder (id : TSyntax ``binderIdent) : Binder :=
  if id.raw[0].isIdent then { id? := some id.raw[0] } else {}

/-- Read an optional binder, defaulting to an unnamed introduction. -/
def optBinder (id? : Option (TSyntax ``binderIdent)) : Binder :=
  (id?.map readBinder).getD {}

/-- Elaborate a term with expected type allowing coercions; return new goals. -/
def elabWithHoles (t : Syntax) (type : Expr) : TacticM (Expr × List MVarId) := withRef t do
  let k := runTermElab (Term.elabTermEnsuringType t (some type))
  let (x, gs) ← withCollectingNewGoalsFrom k (← getMainTag) `eff
  return (← instantiateMVars x, gs)

/-! ### Introductions -/

/-- Start algorithm goal; automatic in most eff tactics. -/
elab (name := tacticEffStart) &"eff_start" : tactic => holeTactic fun hole => return [hole.goal]

/-- One introduction pattern for either an ordinary binder or an input together with its
representation. -/
structure IntroArg where
  /-- The binder naming the variable or the first component of an introduction pattern. -/
  binder : Binder
  /-- The optional binder for the additional effective input evidence. -/
  second? : Option Binder := none


/-- Introduce the requested effective binders and construct their evidence wrappers. -/
def intros (hole : Hole) (args : List IntroArg) (expandInput : Bool := true) :
    TacticM Hole := do
  let (result, ev) ← go 1024 hole.env hole.task args
  hole.assign ev
  return result
where
  go (fuel : Nat) (env A : Expr) (xs : List IntroArg) : TacticM (Hole × Evidence) :=
    match fuel with
    | 0 => throwError "eff: introduction depth exhausted"
    | remaining + 1 => do
      let x :: xs := xs | do
        let g ← hole.new (← normalize A) env
        return (g, g.evidence)
      match ← view A with
      | .all scope input =>
        if x.second?.isSome && !input then throwError "expected INPUT, found ALL"
        let xs :=
          if x.second?.isSome || (expandInput && input) then
            { binder := x.second?.getD { hint := `algorithm } } :: xs
          else xs
        x.binder.withVar scope.α (bi := scope.bi) fun arg => do
          let (g, ev) ← Meta.withIncRecDepth <| go remaining env (scope.atArg arg) xs
          return (g, ← ev.allIntro arg)
      | .arrow B C =>
        if x.second?.isSome then throwError "expected input binder, found arrow"
        let B ← normalize B
        withArrow env B (← x.binder.name) fun env' t h => do
          x.binder.fvar h
          let (g, ev) ← Meta.withIncRecDepth <| go remaining env' C xs
          return (g, ← ev.arrowIntro env B C t h)
      | _ => throwError "expected ALL, INPUT or arrow; got{indentExpr A}"

/-- The paired introduction pattern naming both an input and its effective evidence. -/
syntax inputPair := "(" binderIdent ", " binderIdent ")"
/-- An introduction pattern naming one variable or an input pair. -/
syntax introName := binderIdent <|> inputPair

/-- Convert an introduction pattern to the corresponding binder specifications. -/
def readIntro (x : TSyntax ``introName) : IntroArg :=
  if x.raw[0].getKind == ``binderIdent then { binder := readBinder ⟨x.raw[0]⟩ }
  else ⟨readBinder ⟨x.raw[0][1]⟩, some (readBinder ⟨x.raw[0][3]⟩)⟩

/-- Introduce binders. One name for each INPUT, ALL, or arrow.
For INPUT you can use `(x,h)` to also name the algorithm hypothesis. -/
elab &"eff_intro" xs:(ppSpace colGt introName)+ : tactic =>
  holeTactic fun hole => return [(← intros hole (xs.toList.map readIntro)).goal]

/-! ### Both, ensure, some -/

/-- Split a Both or ensure goal. For ensure, produces algorithm goal
then proof goal. -/
elab (name := tacticEffSplit) &"eff_split" : tactic => holeTactic fun hole => do
  let s := hole.env
  match ← view hole.task with
  | .both A B =>
    let g ← hole.new (← normalize A)
    let h ← hole.new (← normalize B)
    hole.assign (.pair s A B g.evidence h.evidence)
    return [g.goal, h.goal]
  | .ensure p A =>
    let g ← hole.new (← normalize A)
    let hp ← hole.newProof p
    hole.assign (g.evidence.ensure s p A hp)
    return [g.goal, hp.mvarId!]
  | _ => throwError "expected Both or ensure"

/-- Provide witness to SOME or FIND. For FIND, produces goal to compute
it then goal to prove correctness. Any explicit holes in witness go first. -/
elab &"eff_use " t:term : tactic => holeTactic fun hole => do
  let .some scope find ← view hole.task | throwError "expected SOME or FIND"
  let (x, gs) ← elabWithHoles t scope.α
  let s := hole.env
  let B := scope.atArg x
  if find then
    let .ensure p A ← form B | throwError "expected ensure"
    let g ← hole.new (← normalize A)
    let hp ← hole.newProof p
    hole.assign ((g.evidence.ensure s p A hp).someIntro s scope.u scope.α scope.k x)
    return gs ++ [g.goal, hp.mvarId!]
  else
    let g ← hole.new (← normalize B)
    hole.assign (g.evidence.someIntro s scope.u scope.α scope.k x)
    return gs ++ [g.goal]

/-! ### Intermediate results -/

/-- The continuation step for `eff_have` and `eff_obtain`. -/
def obtainFrom (hole : Hole) (task : Expr) (ev : Evidence)
    (binders : List Binder) (final : Binder) : TacticM MVarId := do
  let goalTy ← instantiateMVars (← hole.goal.getType)
  let (k, g) ← loop goalTy task binders
  setProof hole.goal (mkApp k (ev.toRuns hole.env task))
  return g
where
  loop (goalTy A : Expr) : List Binder → TacticM (Expr × MVarId)
    | [] => do
      final.withVar (mkRuns hole.env ev.prog (← normalize A)) fun h => do
        let g ← mkFreshExprSyntheticOpaqueMVar goalTy (← hole.goal.getTag)
        return (← mkLambdaFVars #[h] g, g.mvarId!)
    | x :: xs => do
      match ← view A with
      | .some scope _ =>
        x.withVar scope.α (bi := scope.bi) fun arg => do
          let (k, g) ← loop goalTy (scope.atArg arg) xs
          let k ← mkLambdaFVars #[arg] k
          return (mkApp6 (mkConst ``unpackSome [scope.u]) hole.env ev.prog
            goalTy scope.α scope.k k, g)
      | .ensure p B =>
        x.withVar p fun arg => do
          let (k, g) ← loop goalTy B xs
          let k ← mkLambdaFVars #[arg] k
          return (mkApp6 (mkConst ``unpackEnsure) hole.env ev.prog goalTy p B k, g)
      | _ => throwError "expected SOME or ensure to destruct, got{indentExpr A}"

/-- Add intermediate goal, optionally extracting witnesses on subsequent
goal. `suffices` reverses the order. -/
def haveTask (hole : Hole) (t : Syntax)
    (extract : List Binder) (final : Binder) (reverse : Bool := false) :
    TacticM (List MVarId) := do
  let (A, gs) ← elabWithHoles t (mkConst ``ETask)
  let src ← hole.new A
  let k ← obtainFrom hole A src.evidence extract final
  return gs ++ if reverse then [k, src.goal] else [src.goal, k]

/-- The tactic keyword and optional name for an intermediate effective task. -/
syntax havePrefix :=
  &"eff_have" (ppSpace binderIdent)?

/-- The tactic keyword and extraction pattern for the result of an intermediate task. -/
syntax obtainPrefix :=
  &"eff_obtain" (ppSpace binderIdent)+ (" (" binderIdent ")")?

/-- Extract the name of the intermediate effective hypothesis. -/
def readHave (stx : TSyntax ``havePrefix) : Binder :=
  if stx.raw[1].isNone then {} else readBinder ⟨stx.raw[1][0]⟩

/-- Extract the witness binders and the optional name of the residual effective hypothesis. -/
def readObtain (stx : TSyntax ``obtainPrefix) : List Binder × Binder :=
  (stx.raw[1].getArgs.toList.map fun arg => readBinder ⟨arg⟩,
   if stx.raw[2].isNone then {} else readBinder ⟨stx.raw[2][1]⟩)


/-- Intermediate task. E.g. `eff_have h : getE x` leaves task then
original goal with addition of algorithm hypothesis h.
Use `eff_have h := lemma` to specialize an existing algorithm instead. -/
elab (name := effHave) pre:havePrefix " : " t:term : tactic =>
  holeTactic fun hole => haveTask hole t [] (readHave pre)

/-- Like `eff_have` with goals reversed. -/
elab &"eff_suffices" id:(ppSpace binderIdent)? " : " t:term : tactic =>
  holeTactic fun hole => haveTask hole t [] (optBinder id) true

/-- Intermediate task and destruct its result.
E.g. `eff_obtain x hx : FIND y, p y` for x with hx : p x.
Each name extracts one SOME or ensure binder, and you can include
a final name in parentheses to name the residual algorithm hypothesis,
as in `eff_obtain x hx (alg) : ...`.
Use `eff_obtain x hx := lemma` to unpack the result of a specialized lemma. -/
elab (name := effObtain) pre:obtainPrefix " : " t:term : tactic =>
  let (extract, final) := readObtain pre
  holeTactic fun hole => haveTask hole t extract final

/-! ### Cases and abort -/

/-- Create an effective goal under a branch assumption and abstract its evidence over that
assumption. -/
def branchGoal (hole : Hole) (binder : Binder) (p : Expr) :
    TacticM (MVarId × Evidence) :=
  binder.withVar p fun h => do
    let g ← hole.new hole.task
    let ev := g.evidence
    return (g.goal, { ev with proof := ← mkLambdaFVars #[h] ev.proof })


/-- Branch algorithmically. Leaves goal to decide proposition, positive
goal and negative goal. -/
elab &"eff_cases " id:binderIdent " : " p:term : tactic =>
  holeTactic fun hole => do
    let (p, gs) ← elabWithHoles p (mkSort 0)
    let test ← hole.new (mkGetProp p)
    let binder := readBinder id
    let (g, pos) ← branchGoal hole binder p
    -- Don't associate same syntax with a second variable? We want the same
    -- name on both branches, as with `by_cases`.
    let (h, neg) ← branchGoal hole binder (mkNot p)
    hole.assign (.branch hole.env p hole.task test.evidence pos neg)
    return gs ++ [test.goal, g, h]

/-- Fill program with dummy; leave False goal. -/
elab (name := tacticEffAbort) &"eff_abort" : tactic => holeTactic fun hole => do
  let pf ← hole.newProof (mkConst ``False)
  hole.assign (.abort hole.env hole.task pf)
  return [pf.mvarId!]

/-! ### True / False -/

/-- Recognize a task for deciding a proposition and return the proposition if found. -/
def asDecide? (A : Expr) : MetaM (Option Expr) := do
  let p ← mkFreshExprMVar (mkSort 0)
  unless ← isDefEqD (mkGetProp p) A do return none
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  return some p

/-- Choose a true or false answer for a decision task, leaving the corresponding proof
obligation. -/
def decideConst (hole : Hole) (pos : Bool) : TacticM (List MVarId) := do
  let some p ← asDecide? hole.task | throwError "expected proposition decision task"
  let pf ← hole.newProof (if pos then p else mkNot p)
  hole.assign (if pos then .ofTrue hole.env p pf else .ofFalse hole.env p pf)
  return [pf.mvarId!]

/-- For decision problem, answer true and leave proposition to prove. -/
elab (name := tacticEffTrue) &"eff_true" : tactic => holeTactic fun hole => decideConst hole true

/-- For decision problem, answer false and leave negation to prove. -/
elab (name := tacticEffFalse) &"eff_false" : tactic => holeTactic fun hole => decideConst hole false

/-! ### Change task -/

/-- Replace an effective goal or hypothesis by a definitionally equal task. -/
def changeTask (hole : Hole) (f : Expr → TacticM Expr) (at_ : Option Ident) :
    TacticM (List MVarId) := do
  let tag ← getMainTag
  if let some id := at_ then
    let h ← getFVarId id
    let some (.runs s e A) ← reduceClaim? (← h.getType)
      | throwError "expected Runs hypothesis"
    let (B, gs) ← withCollectingNewGoalsFrom (f A) tag `eff
    return (← hole.goal.changeLocalDecl h (mkRuns s e B)) :: gs
  else
    let (B, gs) ← withCollectingNewGoalsFrom (f hole.task) tag `eff
    return (← hole.goal.change (mkRuns hole.env (mkMVar hole.slot) B)) :: gs

/-- The optional tactic location identifying a local effective hypothesis. -/
syntax effLoc := " at " ident

/-- Read the hypothesis identifier from the location syntax. -/
def readLoc (h : Option (TSyntax ``effLoc)) : Option Ident :=
  h.map fun loc => ⟨loc.raw[1]⟩

/-- Change to defeq task (or with `at h`, change a Runs hypothesis). -/
elab &"eff_change " t:term h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => elabChange e t) (readLoc h)


/-- Recover the universe, type, instance, and value of a representation task. -/
def asGet (A : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let some e ← withDefault <| whnfUntil A ``getE
    | throwError "expected getE"
  return (e.getAppFn.constLevels!.head!, e.getArg! 0, e.getArg! 1, e.appArg!)

/-- Unfold the representation instance to obtain the concrete effective task for the value. -/
def unfoldRep (A : Expr) : MetaM Expr := withDefault do
  let (_, _, inst, x) ← asGet A
  let i ← whnf inst
  unless i.isAppOfArity ``ERep.mk 2 do throwError "could not unfold ERep instance"
  normalize (mkApp i.appArg! x)

/-- Unfold through getE to instance's task. -/
elab &"eff_rep" h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => unfoldRep e) (readLoc h)

/-- Compute via equal value. On `getE x`, `eff_via y` yields tasks to
compute y and prove y = x. -/
elab &"eff_via " t:term : tactic => holeTactic fun hole => do
  let (u, α, inst, x) ← asGet hole.task
  let (y, gs) ← elabWithHoles t α
  let g ← mkHole hole.env hole.slot (mkGetE u α inst y) (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y x)
  setProof hole.goal <| mkApp8 (mkConst ``viaVal [u]) hole.env (mkMVar hole.slot)
    α inst x y (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end

end OAI.NumberTheory.Transcendence.Effective.Tactic
