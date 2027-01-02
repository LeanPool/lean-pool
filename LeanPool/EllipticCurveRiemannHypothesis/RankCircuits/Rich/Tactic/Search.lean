/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Rules

/-!
# Search for the `rich` tactics

Each claim has lazily generated alternatives, each alternative watching
(at most) one premise claim for success. We try to solve a claim by DFS,
up to first cycle on a path; failed claims get marked stale whenever a
watched descendant succeeds. Stale claims can be retried, from the
previous frontier (and get cleaned up in a pass if there are no further
solutions). Important for mutually recursive rules, e.g. between closely
related predicates.

Rules that keep generating new goals can of course cause divergence
(up to resource limits).
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

/-- Index of a search node. -/
abbrev NodeId := Nat
/-- Index of a scope frame. -/
abbrev ScopeId := Nat

/-- The state of an attempt: failed, introducing a binder, waiting on a premise, or done. -/
inductive Step where
  | failed (reason : MessageData)
  | intro (x : Expr) (child : NodeId)
  | needs (p : Plan) (child : NodeId)
  | done (proof : Expr)
  deriving Inhabited

/-- The child node watched by a step, if it has one. -/
def Step.child? : Step → Option NodeId
  | .intro _ c | .needs _ c => some c
  | _ => none

/-- A labelled alternative for a claim together with its current step. -/
structure Attempt where
  /-- The diagnostic message labelling the alternative. -/
  label : MessageData
  /-- The current step of the alternative. -/
  step : Step
  deriving Inhabited

/-- Claim under consideration. Start dirty, `todo := none` (candidates
not yet set up). The watcher set is reverse dependencies (possibly
including stale ones). -/
structure Node where
  /-- The identifier of the scope in which the claim is made. -/
  scope : ScopeId
  /-- The goal expression of the claim. -/
  goal : Expr
  /-- The family form of the goal, when it is a family goal. -/
  family : Option Family

  /-- The candidates not yet tried, or `none` if not yet set up. -/
  todo : Option (List Candidate) := none
  /-- The alternatives created so far for the claim. -/
  attempts : Array Attempt := #[]

  /-- The flag marking that the claim is on the current search path. -/
  busy : Bool := false
  /-- The flag marking that the claim is stale and should be retried. -/
  dirty : Bool := true
  /-- The proof of the claim, once found. -/
  proof : Option Expr := none
  /-- The set of claims that depend on this one, possibly including stale ones. -/
  watchers : Std.HashSet NodeId := {}
  deriving Inhabited

/-- Cache key: either a raw goal or a predicate together with a point. -/
inductive CacheKey where
  | raw (goal : Expr)
  | fiber (pred : Name) (point : Expr)
  deriving BEq, Hashable

/-- Search caches per scope. -/
structure Frame where
  /-- The scope to which the search caches belong. -/
  scope : Scope
  /-- The map from cache keys to the claim nodes created in this scope. -/
  claims : PersistentHashMap CacheKey (List NodeId) := {}
  /-- Share scopes across branches. Key binder type. -/
  children : Std.HashMap Expr (ScopeId × Expr) := {}
  /-- The optional cached frame of the legality solver. -/
  legal : Option LegalMeta.Frame := none
  deriving Inhabited

/-- The search state: rule database, methods, claim nodes and scope frames. -/
structure SearchState where
  /-- The rule database used by the search. -/
  db : Database
  /-- The hooks for extra candidates, special goals and transfer unfolding. -/
  methods : Methods
  /-- The array of all claim nodes. -/
  nodes : PersistentArray Node := {}
  /-- The array of scope frames. -/
  frames : PersistentArray Frame

/-- The search monad: `MetaM` with a `SearchState`. -/
abbrev M := StateT SearchState MetaM

/-- Reads the node with index `i`. -/
def node (i : NodeId) : M Node := do return (← get).nodes[i]!
/-- Reads the frame with index `f`. -/
def frame (f : ScopeId) : M Frame := do return (← get).frames[f]!

/-- Modifies the node with index `i`. -/
def editNode (i : NodeId) (k : Node → Node) : M Unit :=
  modify fun s => { s with nodes := s.nodes.modify i k }

/-- Modifies the frame with index `f`. -/
def editFrame (f : ScopeId) (k : Frame → Frame) : M Unit :=
  modify fun s => { s with frames := s.frames.modify f k }

/-- Runs an action in the local context and instances of the frame `f`. -/
@[inline] def inScope {α : Type} (f : ScopeId) (k : M α) : M α := do
  let s := (← frame f).scope
  withLCtx s.lctx s.insts k

/-- Find or create a node for a goal. Assumes frame context.
Family cache: bucketed on point syntax; share if the whole goal is
equal (`==`) or defeq. This can *exclude* some successful search
paths if a different goal spelling would match better. -/
def intern (f : ScopeId) (type : Expr) : M NodeId := do
  let db := (← get).db
  let t ← predHead db type
  let g? ← family? db t
  let goal := (g?.map (fun g => g.toGoal t)).getD t
  let key := if let some g := g? then .fiber g.pred g.point else CacheKey.raw goal
  let bucket := ((← frame f).claims.find? key).getD []
  for i in bucket do
    let old := (← node i).goal
    if old == goal || (← isDefEqI old goal) then
      trace[NSA.rich.search] "shared claim {i}: {goal}"
      return i

  let i := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push { scope := f, goal, family := g? } }
  editFrame f fun fr => { fr with claims := fr.claims.insert key (i::bucket) }
  trace[NSA.rich] "claim {i}: {goal}"
  return i

/-- The child frame of `f` for a binder of type `d`, created and cached if absent. -/
def childFrame (f : ScopeId) (name : Name) (bi : BinderInfo) (d : Expr) :
    M (ScopeId × Expr) := do
  let fr ← frame f
  if let some child := fr.children[d]? then return child
  withLocalDecl name bi d fun x => do
    let scope ← fr.scope.push (← get).db x
    let child := ((← get).frames.size,x)
    modify fun s => { s with frames := s.frames.push { scope } }
    editFrame f fun fr => { fr with children := fr.children.insert d child }
    return child

/-- Turns a plan into a step: done if it has no premises, otherwise waiting on its first premise. -/
def consume (f : ScopeId) (p : Plan) : M Step :=
  if p.arity == 0 then return .done p.term
  else do
    let .lam _ d .. := p.term | throwError "malformed rich rule application"
    return .needs p (← intern f d)

/-- Advances a waiting step using the proof `h` of its premise. -/
def next (f : ScopeId) (step : Step) (h : Expr) : M Step := do
  match step with
  | .intro x j =>
    inScope (← node j).scope do
      return .done (← mkLambdaFVars #[x] h)
  | .needs p _ =>
    consume f ⟨p.term.bindingBody!.instantiate1 h,p.arity-1⟩
  | _ => throwError "not waiting for premise"

/-- Legality sink with frame-local cache. -/
def legalAttempt (f : ScopeId) (goal : Expr) : M Step := do
  let fr ← frame f
  let init ← if let some x := fr.legal then pure x else do
    let x ← fr.scope.initLegal (← get).db
    editFrame f fun fr => { fr with legal := some x }
    pure x
  try
    let (p,cache) ← LegalMeta.run goal init
    let p ← freeze p
    editFrame f fun fr => { fr with legal := some cache }
    return .done p
  catch ex => return .failed ex.toMessageData

/-- Initialises the list of attempts for the node `i`, introducing binders first. -/
def setup (i : NodeId) : M Unit := do
  let n ← node i
  if n.todo.isSome then return
  let f := n.scope
  if let .forallE name d b bi := n.goal then
    let (f',x) ← childFrame f name bi d
    let j ← inScope f' do intern f' (b.instantiate1 x)
    editNode i fun n => { n with attempts := #[⟨"intro", .intro x j⟩], todo := some [] }
  else if LegalMeta.isLegal n.goal || LegalMeta.isPlot n.goal then
    let step ← legalAttempt f n.goal
    editNode i fun n => { n with attempts := #[⟨"legal",step⟩], todo := some [] }
  else
    let cs ← candidates (← get).db (← get).methods (← frame f).scope n.goal n.family
    editNode i fun n => { n with todo := some cs }

/-- Generate candidates on demand, skipping quiet failures. -/
def attempt? (i : NodeId) (k : Nat) : M (Option Attempt) := do
  repeat
    let n ← node i
    if let some a := n.attempts[k]? then return some a
    let some (c::cs) := n.todo | return none
    editNode i fun n => { n with todo := some cs }
    Core.checkSystem "rich candidate"
    let r ← try pure <| Except.ok (← c.try?)
      catch ex => pure <| Except.error ex.toMessageData
    let step ← match r with
      | .ok none =>
        trace[NSA.rich.match] "{i} × {c.label}"
        continue
      | .error msg =>
        trace[NSA.rich.match] "{i} × {c.label}: {msg}"
        pure <| Step.failed msg
      | .ok (some p) =>
        trace[NSA.rich] "{i}: try {c.label}"
        consume n.scope p
    let a := ⟨c.label,step⟩
    editNode i fun n => { n with attempts := n.attempts.push a }
    return some a
  return none

/-- Marks unsolved watcher nodes as stale, propagating up the watcher graph. -/
def wake (is : List NodeId) : M Unit := do
  let mut todo := is
  repeat
    let i::rest := todo | break
    todo := rest
    let n ← node i
    unless n.dirty || n.proof.isSome do
      trace[NSA.rich.search] "stale {i}"
      editNode i fun n => { n with dirty := true }
      for j in n.watchers do todo := j::todo

/-- Runs an action with increased recursion depth. -/
def incr (k : M Unit) : M Unit := fun s => withIncRecDepth (k s)

/-- Bounded recursion implementing `dfs`; the first argument limits the depth. -/
def dfsAux (recursionLimit : Nat) (i : NodeId) : M Unit :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => incr do
    let n ← node i
    if !n.dirty || n.busy then return
    Core.checkSystem "rich search"
    trace[NSA.rich.search] "visit {i}"
    editNode i fun n => { n with dirty := false, busy := true }
    let f := n.scope
    inScope f do
      setup i
      let mut k := 0
      repeat
        let some a ← attempt? i k | break
        if let some j := a.step.child? then
          trace[NSA.rich] "{i}: {a.label} requires {j}"
          (dfsAux bound) j
          if let some p := (← node j).proof then
            let t ← next f a.step p
            editNode i fun n => { n with attempts := n.attempts.set! k { a with step := t } }
            continue
          editNode j fun n => { n with watchers := n.watchers.insert i }
          if (← node j).dirty then wake [i]
        else if let .done p := a.step then
          trace[NSA.rich] "solved {i} by {a.label}"
          editNode i fun n => { n with dirty := false, proof := some p }
          wake (← node i).watchers.toList
          break
        k := k+1
    editNode i fun n => { n with busy := false }

/-- Depth-first search from the node `i`, with a large fuel bound. -/
def dfs (i : NodeId) : M Unit :=
  dfsAux 1000000000 i
/-- Repeats the depth-first search while the root is stale and returns its proof, if any. -/
def search (root : NodeId) : M (Option Expr) := do
  repeat
    dfs root
    if !(← node root).dirty then break
  return (← node root).proof

end OAI.NumberTheory.RankCircuits.NSA.RichMeta
