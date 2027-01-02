/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.L.Points
public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.L.Solve

/-!
# Generating constraints and tiering the search.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof

/-- Disjunction of literals; given evidence to their complementary
domains, returns a contradiction. -/
structure Wide where
  /-- The literals whose disjunction forms the wide constraint. -/
  lits : Array Lit
  /-- The proof builder deriving a contradiction from evidence for the complementary domains of the
  literals. -/
  refute : Array Ev → Build Expr

/-- Registers a wide clause by interning its literals and merging literals on the same variable. -/
def registerWide (c : Wide) : Register Unit := do
  let mut pos : Std.HashMap Nat Nat := {}
  let mut ds : Array (Nat × Nat) := #[]
  let mut which := #[]
  for l in c.lits do
    let r ← intern l.p
    let d := r.turn (complD (maskOf l.kind))
    let k := pos.getD r.id ds.size
    which := which.push (k,d,r.r)
    if k < ds.size then
      let d := d &&& ds[k]!.2
      if d == 0 then return
      ds := ds.set! k (r.id,d)
    else
      ds := ds.push (r.id,d)
      pos := pos.insert r.id k
  pushBox <| nogood ds fun es =>
    c.refute (which.map fun (k,d,s) => (es[k]!.relax d).scale s)

/-- Cash problem plus log points and products. -/
structure Input extends Problem where
  /-- Points from log expressions -/
  supplied : Array Point
  /-- Products from parse: both factors and result included in seeds -/
  prods : Array (Vec × Vec)
  /-- The wide disjunctive constraints of the input. -/
  wide : Array Wide

/-- All vectors occurring in the seeds, facts, clauses, wide clauses and edges of the input. -/
def Input.core (s : Input) : Array Vec :=
  s.seeds ++ (s.facts.map (·.p)) ++
  s.clauses.flatMap (fun c => #[c.a.p, c.b.p]) ++
  s.wide.flatMap (fun c => c.lits.map (·.p)) ++
  s.edges.flatMap fun (p,q) => #[p,q]

/-- State tracking known factor ids, factors, registered products and compared pairs. -/
structure Tracker where
  /-- IDs of factors -/
  known : Std.HashSet Nat := {}
  /-- The array of identifiers of the tracked factors. -/
  factors : Array Nat := #[]
  /-- The set of registered products, recorded as pairs of natural number identifiers. -/
  prods : Std.HashSet (Nat × Nat) := {}
  /-- The set of pairs of vectors that have already been compared. -/
  cmp : Std.HashSet (Vec × Vec) := {}

/-- The monad for tracking factors over constraint registration. -/
abbrev Track := StateT Tracker Register

/-- Registers `p` as a factor unless it is a constant, returning its id. -/
def seed? (p : Vec) : Track (Option Nat) := do
  if p.asConst?.isSome then return none
  let i := (← intern p).id
  unless (← get).known.contains i do
    modify fun s => {s with known := s.known.insert i, factors := s.factors.push i}
  return some i

/-- Registers `p` as a factor. -/
def seed (p : Vec) : Track Unit := discard <| seed? p

/-- Registers the product of factors `i` and `j`, once per unordered pair. -/
def edge (i j : Nat) : Track Unit := do
  let key := (min i j, max i j)
  unless (← get).prods.contains key do
    modify fun s => {s with prods := s.prods.insert key}
    product i j

/-- Registers products of all pairs of known factors. -/
def cross : Track Unit := do
  let fs := (← get).factors
  for i in [:fs.size] do
    for j in [:i+1] do edge fs[i]! fs[j]!
/-- Monomials with multiple product decompositions (into two
nonconstant terms from factors). -/
def ambiguous (keys : Array Nat) : Work (Std.HashSet Nat) := do
  let mut once : Std.HashSet Nat := {}
  let mut many : Std.HashSet Nat := {}
  for i in [:keys.size] do
    let p := keys[i]!
    -- Require degree≥2 on p (monomials of degree 2 are unambiguous)
    if Key.degree p < 2 then continue
    spend keys.size
    for q in keys do
      if Key.degree q == 1 || p ≤ q then
        let k := p+q
        if once.contains k then many := many.insert k
        else once := once.insert k
  return many

/-- Products overlapping on a nonconstant pair. -/
def touch (ambi := false) : Track Unit := do
  let mut uses : Std.HashMap Nat (List Nat) := {}
  for i in (← get).factors do
    uses := (← getThe DB).vars[i]!.fold (fun u k _ =>
      if k == 0 then u else u.alter k fun l => some (i :: l.getD [])) uses
  let keys := uses.keysArray
  let init ← if ambi then ambiguous keys else pure {}
  let active := (← getThe DB).vars.foldl (init := init) fun s p =>
    p.fold (fun s k _ => s.insert k) s
  -- Cheaper of iterating keys × targets and keys × keys
  let ts := active.toArray.filter (fun k => Key.degree k > 1)
  for p in keys do
    let mut hits := #[]
    spend (1 + (min keys.size ts.size)/4)
    if keys.size < ts.size then
      for q in keys do
        if p ≤ q && active.contains (p+q) then hits := hits.push q
    else
      for t in ts do
        if p+p ≤ t && uses.contains (t-p) then hits := hits.push (t-p)
    for q in hits do
      for i in uses[p]! do
        for j in uses[q]! do
          spend 1
          edge i j

/-- Registers a fact and seeds its polynomial. -/
def give (f : Fact) : Track Unit := do
  fact f
  seed f.p

/-- Registers a two-literal clause and seeds both polynomials. -/
def clause (c : Clause) : Track Unit := do
  registerClause c
  seed c.a.p
  seed c.b.p

variable (ps : Points)

/-- Registers the order comparison between two log points, once for each sign variant. -/
def compare (x y : Vec) : Track Unit := do
  if (← get).cmp.contains (x,y) then return
  if x.isZero || y.isZero || x == y || x == -y then return
  spend (4+x.size+y.size)
  modify fun s => { s with cmp :=
    (((s.cmp.insert (x,y)).insert (y,x)).insert (-x,-y)).insert (-y,-x) }
  ps.theory.registerPair (ps.get! x) (ps.get! y)

/-- For a relevant difference add order box, also use log difference
as a factor (to help with powers). -/
def pairDiff (x y : Vec) : Track Unit := do
  compare ps x y
  seed ((ps.get! x).l + -(ps.get! y).l)

namespace Finger

-- Linear fingerprint for picking pairs; needn't be exact.
/-- The prime modulus `2147483647`. -/
def prime : Nat := 2147483647

/-- The modular inverse of `x` modulo `prime`, via the Bézout coefficient. -/
def inv (x : Nat) : Nat :=
  if x == 1 then 1
  else ((Nat.gcdA x prime) % (prime:Int)).toNat

/-- A modular fingerprint of a vector computed from its coefficients and hashed keys. -/
def val (x : Vec) : Nat :=
  x.fold (fun n k c =>
    (n + ((c.num % (prime:Int)).toNat * inv (c.den % prime) *
      (mixHash 12387 (hash k)).toNat)) % prime) 0

end Finger

open Finger in
/-- Registers comparisons between points whose fingerprints differ by a wanted value. -/
def direct (s : Input) : Track Unit := do
  let wanted := s.core.foldl (init := ({} : Std.HashSet Nat)) fun w v =>
    let i := Finger.val v
    (w.insert i).insert ((prime-i)%prime)
  let as := ps.all.filter (!·.x.isZero)
  let xs := as.map (Finger.val ∘ Point.x)
  for i in [:xs.size] do
    spend (1+i/4)
    let x := xs[i]!
    for j in [:i] do
      let y := xs[j]!
      if wanted.contains ((prime+x-y)%prime) then pairDiff ps as[i]!.x as[j]!.x
      if wanted.contains ((x+y)%prime) then pairDiff ps as[i]!.x (-as[j]!.x)
  let ls := s.supplied.map (Finger.val ∘ Point.l)
  for i in [:ls.size] do
    spend (1+i/4)
    for j in [:i] do
      if wanted.contains ((prime+ls[i]!-ls[j]!)%prime) then
        compare ps s.supplied[i]!.x s.supplied[j]!.x
        compare ps s.supplied[i]!.x (-s.supplied[j]!.x)

/-- Initial registration of clauses, facts, wide clauses, seeds, edges and products from the input.
-/
def setup (s : Input) : Track Unit := do
  fact (Fact.pos 1)
  fact Fact.zero
  for c in s.clauses do clause c
  for f in s.facts do give f
  for c in s.wide do
    registerWide c
    for l in c.lits do seed l.p
  for p in s.seeds do seed p
  for (p,q) in s.edges do
    let i ← seed? p
    let j ← seed? q
    if let (some i, some j) := (i,j) then edge i j
  for f in ps.facts do give f
  for (x,y) in s.prods do
    if x.asConst?.isSome && y.asConst?.isSome then continue
    if x.isZero || y.isZero then continue
    let p := ps.get! x
    let q := ps.get! y
    let r := ps.get! (x*y)
    if x == y then give (ps.theory.square p r)
    else
      let c := ps.theory.prod p q r
      unless c.b.p.isZero do clause c
  for p in ps.all do ps.theory.registerZero p
  direct ps s

/-- Registers comparisons with one and tangent constraints for every log point. -/
def extra : Track Unit := do
  for p in ps.all do
    compare ps p.x 1
    compare ps (-p.x) 1
    ps.theory.registerTangent p
    ps.theory.registerTangent (ps.theory.neg p)

/-- Registers comparisons between all pairs of log points and their negations. -/
def dense : Track Unit := do
  for i in [:ps.all.size] do
    let x := ps.all[i]!.x
    for j in [:i] do
      compare ps x ps.all[j]!.x
      compare ps x (-ps.all[j]!.x)

/-- Search knobs. -/
structure Params where
  /-- The search tier, `4` by default. -/
  tier : Nat := 4
  /-- The search flag `allPairs`, false by default. -/
  allPairs : Bool := false
  /-- The search parameter bounding or counting splits, `80` by default. -/
  splits : Nat := 80
  /-- The search effort parameter, `400000` by default. -/
  effort : Nat := 400000

/-- The constraint generation step for a search tier. -/
def escalate (tier : Nat) (s : Input) (cfg : Params) : Track Unit :=
  match tier with
  | 0 => setup ps s
  | 1 => do
    extra ps
    if cfg.allPairs then dense ps
    touch
  | 2 => touch
  | 3 => do
    touch true
    touch
  | _ => cross

/-- Runs the tiers up to the configured one, generating constraints and searching for a certificate.
-/
def solve (s : Input) (cfg : Params) : Register (Except Unsolved Cert) := do
  let last := min cfg.tier 4
  let mut tr : Tracker := {}
  let mut state := {}
  for i in [:last+1] do
    trace[lcash] "tier {i} budget {← getThe Nat}"
    tr := (← escalate ps i s cfg tr).2
    trace[lcash] "vars {(← get).vars.size} boxes {(← get).boxes.size} prods {tr.prods.size} cmp \
        {tr.cmp.size/4}"
    if (← get).boxes.size > 50000 then throwError "lcash: too many constraints"
    let depth := if i == last then cfg.splits else i+3
    let budget := if i == last then cfg.splits else min cfg.splits (12+i*2)
    match ← runTier state depth budget with
    | .error c => return .ok c
    | .ok (st, leaf) =>
      if i == last then return .error leaf
      state := st
  throwError "lcash: internal tier error"

/-- Runs the planner and solver on a theory, world and input, returning a proof or the unsolved
state. -/
def run (t : Theory) (w : World) (s : Input) (cfg : Params) :
    CoreM (Except Unsolved Expr) := do
  let go : Work (Except Unsolved Expr) := do
    let ps ← Points.create t w.atoms.size s.supplied s.seeds
    trace[lcash] "log points {ps.all.size}, extra atoms {ps.logs.size}"
    match (← solve ps s cfg {}).1 with
    | .ok c =>
      match ps.extend w >>= (Build.finish · c.pf) with
      | .ok proof => return .ok proof
      | .error message => throwError "lcash: {message}"
    | .error e => return .error e
  let (r, k) ← go cfg.effort
  trace[lcash] "effort {cfg.effort-k}"
  return r

end OAI.NumberTheory.RankCircuits.Cash.L
