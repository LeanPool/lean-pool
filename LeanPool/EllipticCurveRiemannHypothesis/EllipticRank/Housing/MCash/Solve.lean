/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.L.Front
public meta import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.MCash.Triangle

/-! # Search procedure of the `mcash` solver -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
open Lean Proof

/-- Limits for the solver: the number of case splits and the effort budget. -/
structure Settings where
  /-- The limit on the number of case splits, defaulting to `80`. -/
  splits : Nat := 80
  /-- The effort budget of the solver, defaulting to `400000`. -/
  effort : Nat := 400000

/-- Register a magnitude triangle given x + y = z. -/
def triangle (theory : Theory) (z x y : Point) : Register Unit := do
  let d := z.l + -(1 : Vec)
  let g := x.l + -d
  let h := y.l + -d
  let e := x.x + -y.x
  if z.x.size * e.size > 50 then return
  let sel := z.x * e
  let refs ← #[z.x, x.x, y.x, g, h, sel].mapM intern
  let rows := #[Triangle.rZ, Triangle.rX, Triangle.rY, Triangle.rG, Triangle.rH, Triangle.rS]
  pushBox ⟨refs.zipWith Ref.stub rows, 31, fun es => do
    let es := es.zipWith (fun e ref => e.scale ref.r) refs
    let args ← #[z.x, x.x, y.x, z.l, x.l, y.l, d, g, h, e, sel].mapM vl
    theory.ap ``Triangle.conflict (args ++ #[← addOk x.x y.x,
      ← z.pf, ← x.pf, ← y.pf, ← addOk d 1, ← addOk g d, ← addOk h d,
      ← addOk e y.x, ← mulOk z.x e] ++
      es.map (fun e => mkRawNatLit e.d) ++ (← es.mapM (·.pf)) ++ #[rflTrue])⟩

variable (ps : Points)

open Finger in
/-- Records triangle constraints for pairs of points whose sum is also a registered point. -/
def triangles : Register Unit := do
  let points := ps.all.filter (!·.x.isZero)
  let keys := points.map (Finger.val ∘ Point.x)
  let wanted := keys.foldl (init := ({} : Std.HashSet Nat)) fun s k =>
    (s.insert k).insert ((prime-k)%prime)
  let tryPair : Vec → Vec → Register Unit := fun x y => do
    if let some z := ps.map[x+y]? then
      unless z.x.isZero do
        spend 10
        triangle ps.theory z (ps.get! x) (ps.get! y)
  for i in [:keys.size] do
    let a := keys[i]!
    let x := points[i]!.x
    let xn := x.asConst?.isSome
    spend (1 + i/4)
    for j in [:i+1] do
      let b := keys[j]!
      if xn && points[j]!.x.asConst?.isSome then continue
      if wanted.contains ((a+b)%prime) then tryPair x points[j]!.x
      if i != j && wanted.contains ((prime+a-b)%prime) then tryPair x (-points[j]!.x)

/-- Prefer splitting the triangle selector when the left side is known
nonzero and neither summand yet suffices in log-magnitude.
Treat any summand of uncertain status as zero. -/
def choose (db : DB) (s : Node) (heat : Heat) (lo hi : Nat) :
    Work (Option (Nat × Nat)) := do
  let nonzero := fun (i : Nat) => domain s i &&& 4 == 0
  let mut best := none
  for i in [lo:hi] do
    spend 1
    let b := db.boxes[i]!
    unless nonzero b.rs[0]!.id do continue
    let cases := possible s b
    if cases &&& 3 == 0 || cases &&& 12 == 0 then continue
    let left := nonzero b.rs[1]!.id &&
      cases &&& 3 &&& model s b.rs[3]! != 0
    let right := nonzero b.rs[2]!.id &&
      cases &&& 12 &&& model s b.rs[4]! != 0
    if !(left || right) then
      let r := b.rs[5]!
      let d := domain s r.id &&& r.pull 3
      if d != 0 && d != domain s r.id then
        best := offer heat best r.id d
  if best.isSome then return best
  choice db s heat
where
  model (s : Node) (r : Stub) : Nat :=
    r.allows (signBit (LP.eval s.lp db.vars[r.id]!))

-- Adapted from L.runTier
/-- Depth-bounded saturation and case-splitting search over boxes, returning a certificate or the
unsolved state. -/
def search (lo hi : Nat) (start : BaseState) (depth limit : Nat) :
    Register (Except Cert (BaseState × Unsolved)) := do
  let mut s := start.root
  let mut heat := start.heat
  let mut ls := start.learned
  let mut stack : Array Node := #[]
  let mut choices := 0
  repeat
    spend 10
    let (r, t) ← (saturate (← get)).run s
    trace[lcash.search]
        "level {t.level} lp {t.lp.facts.size} pivots {t.lp.pivots} trail {t.trail.size}"
    match r with
    | .error c =>
      match ← analyze t c heat with
      | .error c => return .error { pf := closeLearned ls c.pf }
      | .ok ((box,lemmaPf), jump, heat') =>
        trace[lcash.search] "conflict core {box.rs.size}; backtrack to {jump}"
        s := stack[jump]!
        stack := stack.take jump
        pushBox box
        ls := lemmaPf :: ls
        heat := heat'
    | .ok _ =>
      let cut ← choose (← get) t heat lo hi
      if cut.isNone || t.level >= depth || choices >= limit then
        trace[lcash] "paused ({choices} splits, model {cut.isNone})"
        return .ok (⟨stack[0]?.getD t, heat, ls⟩, ⟨t, cut.isSome⟩)
      let (i,d) := cut.get!
      trace[lcash.search] "decision {choices} var {i} := {d}"
      choices := choices+1
      stack := stack.push t
      s ← narrow (← get) {t with level := t.level+1} i d default
  throwError "internal error"

/-- Sets up the points and triangle constraints, then searches for a certificate. -/
def solve (s : Input) (cfg : Settings) : Register (Except Unsolved Cert) := do
  discard <| (setup ps s).run {}
  let lo := (← get).boxes.size
  triangles ps
  trace[lcash] "Magnitude: {(← get).vars.size} vars, {(← get).boxes.size} boxes"
  if (← get).boxes.size > 50000 then throwError "mcash: too many constraints"
  match ← search lo (← get).boxes.size {} cfg.splits cfg.splits with
  | .error c => return .ok c
  | .ok (_, leaf) => return .error leaf

/-- Additional seeds, sorted for predictable order. -/
def seeds (st : Parse.State) : Array Vec :=
  let ps := st.cache.fold (init := ({} : Std.HashSet Vec)) fun a _ n => a.insert n.p
  let list := fun x : Vec => x.fold (fun (l : List Int) k r => k :: r.num :: r.den :: l) []
  ps.toArray.qsort fun x y =>
    (Ord.compare (hash x) (hash y) |>.then (Ord.compare (list x) (list y))).isLT

/-- Runs the solver on an input and, on success, builds the proof expression from the certificate.
-/
def run (t : Theory) (w : World) (st : Parse.State) (s : Input) (cfg : Settings) :
    CoreM (Except Unsolved Expr) := do
  let work : Work (Except Unsolved Expr) := do
    let s := { s with seeds := s.seeds ++ seeds st }
    let ps ← Points.create t w.atoms.size s.supplied s.seeds
    trace[lcash] "log points {ps.all.size}"
    match (← (solve ps s cfg).run {}).1 with
    | .ok c =>
      match ps.extend w >>= (Build.finish · c.pf) with
      | .ok proof => return .ok proof
      | .error message => throwError "lcash: {message}"
    | .error e => return .error e
  let (r, k) ← work cfg.effort
  trace[lcash] "effort {cfg.effort-k}"
  return r

end OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
