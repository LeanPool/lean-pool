/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Chase.Matrix

/-!
# Chase engine

The program is made up of relational rules with two types of trigger: insertion
of a single new fact in a table, or a join of two tables finding a new match.
Here "new" throughout is modulo linear span. The rules produce new facts, and
possibly also schedule *expansions*, which may add fresh witness elements.

The engine is generic, with the specific rules used for sheets given separately.
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase

/-- Jobs for the linear database. Fast queue. -/
structure Job where
  /-- The table receiving the row. -/
  tab : Tab
  /-- The row to be inserted. -/
  row : Row
  deriving Inhabited

/-- A job inserting a single fact into table `t`. -/
@[inline] def emit (t : Tab) (a : Fact) : Job := ⟨t, .single a⟩

/-- Slow queue. Add one witness element (computed lazily) and produce new facts.
Skip if the `key` is already in the span of `tab`. E.g., when generating the value
of `f x`, code by `x` in the graph table of `f`; if its value is already known,
there is no need to add a witness! -/
structure Expansion where
  /-- The delay before the expansion is performed. -/
  delay : Nat
  /-- The table associated with the expansion. -/
  tab : Tab
  /-- The key vector at which the expansion is requested. -/
  key : Vec
  /-- The lazily built witness expression for the new value. -/
  witness : Thunk Lean.Expr
  /-- The jobs produced from the witness vector. -/
  fire : Vec → List Job
  deriving Inhabited

/-- Rules to apply upon getting a new fact (or a new match, so a pair of facts,
in the case of a join). -/
structure Rules where
  /-- The rules that produce jobs immediately from a new row. -/
  now : List (Row → List Job) := []
  /-- The rules that produce delayed expansions from a new row. -/
  later : List (Row → Expansion) := []
  deriving Inhabited

/-- A table of the chase program: its description and the rules triggered by it. -/
structure Table where
  /-- The description of the table. -/
  desc : Desc
  /-- The rules triggered by new entries in the table. -/
  rules : Rules := {}
  deriving Inhabited

/-- A chase program: an array of tables, starting with the equation table. -/
structure Program where
  /-- The tables of the program, indexed by position. -/
  tables : Array Table := #[{desc := .single .eqn}]
  deriving Inhabited

/-- The description of table `t`. -/
def Program.desc (p : Program) (t : Tab) : Desc := p.tables[t]!.desc

/-- The predicate of a single table, with a default for pair tables. -/
def Program.pred (p : Program) (t : Tab) : Pred :=
  match p.desc t with
  | .single k => k
  | _ => default

/-- Program assembly monad. -/
abbrev GenM := StateM Program

namespace GenM

/-- Adds a new single table for the predicate and returns its index. -/
def addPred (pred : Pred) : GenM Tab := modifyGet fun p =>
  (p.tables.size, ⟨p.tables.push { desc := .single pred }⟩)

private def update (t : Tab) (f : Rules → Rules) : GenM Unit :=
  modify fun p => ⟨p.tables.modify t fun s => { s with rules := f s.rules }⟩

/-- Registers an immediate rule on table `t`. -/
def now (t : Tab) (f : Fact → List Job) : GenM Unit :=
  update t fun rs => { rs with now := (fun r => f r.a) :: rs.now }

/-- Registers a delayed expansion rule on table `t`. -/
def later (t : Tab) (f : Fact → Expansion) : GenM Unit :=
  update t fun rs => { rs with later := (fun r => f r.a) :: rs.later }

/-- Join rule: `f` is called for new matches where the chosen coordinate (y if
`second`) of a `p` fact equals the x of a `q` fact.
Special case: `q` can be table 0 for equations (so only its zero fact plus
equation-neutral propagation; `now` rules on this table are never used). -/
def meet (c : Ctx) (p q : Tab) (second : Bool) (f : Fact → Fact → List Job) :
    GenM Unit := do
  let s := (← get).pred p
  let t := (← get).pred q
  let j ← modifyGet fun prog =>
    (prog.tables.size, ⟨prog.tables.push
      { desc := .pair s t, rules := { now := [fun r => f r.a r.b] } }⟩)
  let ps := Fact.zfact c s
  let qt := Fact.zfact c t
  now p fun a =>
    let v := if second then a.y else a.x
    [⟨j, ⟨Vec.scale c (-1) v, a, qt⟩⟩]
  now q fun b =>
    [⟨j, ⟨b.x, ps, b⟩⟩]

end GenM

/-- Resource limits of the solver: steps, variables, delay and a trace flag. -/
structure Limits where
  /-- The maximum number of solver steps. -/
  steps : Nat
  /-- The maximum number of variables. -/
  vars : Nat
  /-- The maximum delay level allowed for expansions. -/
  delay : Nat
  /-- Whether to record a trace of the expansions performed. -/
  trace : Bool := false

/-- A solver query: context, program, target table, target vector and limits. -/
structure Query where
  /-- The proof context of the query. -/
  c : Ctx
  /-- The chase program to run. -/
  prog : Program
  /-- The table in which the goal fact is sought. -/
  target : Tab
  /-- The target vector to be derived. -/
  key : Vec
  /-- The resource limits for the run. -/
  limits : Limits

/-- Solver statistics: number of steps, level reached and optional trace of expansions. -/
structure Stats where
  /-- The number of solver steps performed. -/
  steps : Nat := 0
  /-- The delay level reached by the solver. -/
  level : Nat := 0
  /-- If enabled, trace expansions performed. -/
  trace : List String := []
  deriving Inhabited

private structure Fifo (α : Type) where
  front : List α := []
  back : List α := []

private def Fifo.push {α} (q : Fifo α) (a : α) : Fifo α := { q with back := a::q.back }

private def Fifo.pop? {α} : Fifo α → Option (α × Fifo α)
  | ⟨a::xs, ys⟩ => some (a, ⟨xs, ys⟩)
  | ⟨[], ys⟩ => match ys.reverse with
    | [] => none
    | a::xs => some (a, ⟨xs, []⟩)

private structure Machine where
  stats : Stats := {}
  mat : Matrix := {}
  fast : Fifo Job := {}
  slow : Array (Fifo Expansion)

namespace Machine

private def enqueue (m : Machine) (js : List Job) : Machine :=
  { m with fast := js.foldl Fifo.push m.fast }

private def point (c : Query) (m : Machine) (t : Tab) (r : Row) : Machine :=
  let rules := c.prog.tables[t]!.rules
  let m := rules.now.foldl (fun m f => m.enqueue (f r)) m
  rules.later.foldl (fun m f =>
    let e := f r
    if e.key.zero then m
    else { m with slow := m.slow.modify (m.stats.level + e.delay) (·.push e) }) m

private def residual (c : Query) (m : Machine) (t : Tab) (r : Row) : Machine :=
  match c.prog.desc t with
  | .single (.graph arr) =>
    { m with fast := m.fast.push (emit 0 (.kernel c.c arr r.a)) }
  | .single _ => m
  | .pair .. => point c m t r

private def probe (c : Query) (m : Machine) : Option Fact :=
  m.mat.lookup c.c c.target (c.prog.pred c.target) c.key

private def insert (c : Query) (m : Machine) (t : Tab) (r : Row) :
    Except String (Option Fact × Machine) := do
  if t == c.target && r.a.x == c.key then return (some r.a, m)
  if t == 0 then
    let (new, hits, mat) ← m.mat.addEq c.c c.prog.desc r.a
    let m := { m with mat }
    if !new then return (none, m)
    let m := hits.foldl (fun m (t',r') => residual c m t' r') m
    return (probe c m, m)
  else
    let d := c.prog.desc t
    let (new, hit?, mat) ← m.mat.add c.c t d r
    let m := { m with mat }
    let m := match hit? with
      | some w => residual c m t w
      | none => m
    if !(new && (d matches .single _)) then return (none, m)
    let m := point c m t r
    return ((if t == c.target then probe c m else none), m)

private def tick (m : Machine) : Machine :=
  { m with stats := { m.stats with steps := m.stats.steps + 1 } }

private def expand (c : Query) (m : Machine) (e : Expansion) : Machine :=
  let trace :=
    if c.limits.trace then
      s!"@{m.stats.level} g{m.mat.size} from t{e.tab}({e.key.fmt})" :: m.stats.trace
    else m.stats.trace
  let jobs := e.fire (.atom ⟨m.mat.size, e.witness.get⟩)
  enqueue { m with mat := m.mat.extend, stats := { m.stats with trace } } jobs

end Machine

/-- The outcome of a solver run: statistics, variable count and either the proving fact or an error.
-/
structure Report where
  /-- The statistics of the run. -/
  stats : Stats
  /-- The number of variables in use. -/
  vars : Nat
  /-- The proving fact on success, or an error message. -/
  result : Except String Fact

namespace Machine

private def done (m : Machine) (result : Except String Fact) : Report :=
  ⟨m.stats, m.mat.size, result⟩

private def run (c : Query) (m : Machine) : Nat → Report
  | 0 => m.done (.error "chase step limit")
  | fuel+1 =>
    match m.fast.pop? with
    | some (j, fast) =>
      let m := tick { m with fast }
      let stats := m.stats
      let size := m.mat.size
      match insert c m j.tab j.row with
      | .error s => ⟨stats, size, .error s⟩
      | .ok (some a, m) => m.done (.ok a)
      | .ok (none, m) => run c m fuel
    | none =>
      let i := m.stats.level
      match m.slow[i]? with
      | none => m.done (.error "chase queue exhausted")
      | some q =>
        match q.pop? with
        | none => run c { m with stats := { m.stats with level := i+1 } } fuel
        | some (e, q') =>
          let m := tick { m with slow := m.slow.modify i (fun _ => q') }
          if m.mat.contains c.c e.tab e.key then run c m fuel
          else if c.limits.vars ≤ m.mat.size then m.done (.error "chase generator limit")
          else run c (expand c m e) fuel

end Machine

/-- Runs the chase machine on the seed jobs until the query target is found or limits are reached.
-/
def solve (q : Query) (numVars : Nat) (seeds : Array Job) : Report :=
  let m : Machine :=
    { mat := ⟨Array.replicate numVars {}⟩
      fast := { front := seeds.toList }
      slow := Array.replicate (q.limits.delay + 1) {} }
  match m.probe q with
  | some f => m.done (.ok f)
  | none => m.run q q.limits.steps

end OAI.NumberTheory.BSD.RADCOM.Chase
