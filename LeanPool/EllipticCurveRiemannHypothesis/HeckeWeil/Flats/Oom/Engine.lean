/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.Forward
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom.Template

/-!
# `oom`: Building the linear relaxation

Two levels L (log) and V (value) on nat expressions. Variables by syntax and level.
Start with some clauses to refute (like L x < L y, from the negation of a goal).
This creates "demands" for bounds (lower on L x, upper on L y). For each
demand add clauses:

* structural laws for the nat expression (using Arithmetic),
* comparison edges from hints (Rules and Peak).

Iterate to closure: new demands on the variables used in the new clauses (apart
from the demand variable), according to coefficient sign.

Special cases of note:

* Rules for L (clog x) based on syntax and hints on x.
  (For V (clog x) instead we can just go to L x.)
* `Binary` recognition gives improved lower bound on L of a quotient.

The clauses get passed to a solver (Forward and/or FM).
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

namespace C
local notation "c" => Nat.clog 2

theorem add (x y : ℕ) : c (x + y) ≤ max (c x) (c y) + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  have a := (Nat.clog_le_iff_le_pow (by decide)).1 (le_max_left (c x) (c y))
  have b := (Nat.clog_le_iff_le_pow (by decide)).1 (le_max_right (c x) (c y))
  rw [pow_succ]
  omega

theorem addL (x y : ℕ) : c x ≤ c (x + y) := Nat.clog_monotone _ (by omega)
theorem addR (x y : ℕ) : c y ≤ c (x + y) := Nat.clog_monotone _ (by omega)

theorem mul (x y : ℕ) : c (x * y) ≤ c x + c y := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) x) (Nat.le_pow_clog (by decide) y)

theorem pow (x y : ℕ) : c (x ^ y) ≤ c x * y := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) _

theorem two (x : ℕ) : c (2 ^ x) = x := Nat.clog_pow _ _ (by decide)

theorem sub (x y : ℕ) : c (x - y) ≤ c x := Nat.clog_monotone _ (by omega)
theorem div (x y : ℕ) : c (x / y) ≤ c x := Nat.clog_monotone _ (Nat.div_le_self ..)

theorem mini (x y : ℕ) : c (min x y) = min (c x) (c y) :=
  (Nat.clog_monotone _).map_min
theorem maxi (x y : ℕ) : c (max x y) = max (c x) (c y) :=
  (Nat.clog_monotone _).map_max

theorem self (x : ℕ) : c x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_two_pow_self.le)

theorem num (x y : ℕ) (e : x = y) (n : ℕ)
    (a : decide (y ≤ 2 ^ n) = true)
    (b : ((n == 0) || decide (2 ^ (n - 1) < y)) = true) : c x = n := by
  subst x
  have := (Nat.clog_le_iff_le_pow (by decide)).2 (of_decide_eq_true a)
  have b : n = 0 ∨ 2 ^ (n - 1) < y := by simpa using b
  rw [← not_le, ← Nat.clog_le_iff_le_pow (by decide)] at b
  omega
end C

theorem expZero (x y : ℕ) (e : y = 0) : x ^ y = 1 := by rw [e, pow_zero]
theorem divZero (x y : ℕ) (e : y = 0) : x / y = 0 := by rw [e, Nat.div_zero]

theorem binary_zero (x : ℕ) (e : x = 0) : Binary x := .inl e

theorem binary_num (x y : ℕ) (e : x = y) (n : ℕ)
    (p : decide (y = 2 ^ n) = true) : Binary x :=
  .inr ⟨n, e.trans (of_decide_eq_true p)⟩

theorem binary_eq (x y : ℕ) (e : x = y) (b : Binary y) : Binary x := e ▸ b

open Lean Meta FM

meta section

/-- Hints extended with mutable caches of comparison edges and `Binary` proofs, and a set of
expressions named `no`. -/
structure Driver extends Hints where
  /-- Mutable cache of comparison facts, keyed by an expression together with a Boolean. -/
  edgeCache : IO.Ref (Std.HashMap (Expr × Bool) (Array Fact))
  /-- Mutable cache mapping expressions to expressions, used to store `Binary` proofs. -/
  binaries : IO.Ref (Std.HashMap Expr Expr)
  /-- Mutable set of expressions held in the reference named `no`. -/
  no : IO.Ref (Std.HashSet Expr)

/-- A `Driver` over the hints `h` with empty caches. -/
def driver (h : Hints) : MetaM Driver :=
  return ⟨h, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {}⟩

/-- The cached comparison facts bounding `x` from above if `up`, otherwise from below, omitting
trivial ones. -/
def Driver.edges (d : Driver) (x : Expr) (up : Bool) : MetaM (Array Fact) := do
  -- Stop at literals.
  if (num? x).isSome then return #[]
  if let some es := (← d.edgeCache.get)[(x, up)]? then return es
  let mut es ← d.toHints.edges x up
  if up then
    if let some f ← Peak.run d.toHints x then es := es.push f
  es := es.filter fun e => e.x != e.y
  let es' := es
  d.edgeCache.modify (·.insert (x, up) es')
  return es

namespace Driver

-- Try to prove Binary recursively (allowing cycles of equations). Negative
-- cache here is only heuristic; e.g., success on x could enable y which previously
-- failed.
/-- Bounded recursion implementing `tryBinary`; the first argument limits the depth. -/
private def tryBinaryAux (recursionLimit : Nat) (d : Driver) (x : Expr)
    (visiting : Std.HashSet Expr) :
    MetaM (Option Expr) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 =>
    let go visiting : MetaM (Option Expr) := do
      match form x with
      | .num 0 h => return some (mkApp2 (mkConst ``binary_zero) x h)
      | .num n h =>
        if n == 2 ^ n.log2 then
          return some (mkApp5 (mkConst ``binary_num) x (mkRawNatLit n) h (mkRawNatLit n.log2) ok)
      | .bin .pow a b =>
        if let some ha ← d.tryBinaryAux bound a visiting then
          return some (mkApp3 (mkConst ``Binary.pow) a b ha)
      | .bin op a b =>
        if op == .mul || op == .div then
          if let some ha ← d.tryBinaryAux bound a visiting then
            if let some hb ← d.tryBinaryAux bound b visiting then
              let lem := if op == .mul then ``Binary.mul else ``Binary.div
              return some (mkApp4 (mkConst lem) a b ha hb)
      | _ => pure ()
      for f in ← d.edges x true do
        if f.rel == .eq then
          if let some hy ← d.tryBinaryAux bound f.y visiting then
            return some (mkApp4 (mkConst ``binary_eq) x f.y f.pf hy)
      return none
    withIncRecDepth do
      if let some p := (← d.binaries.get)[x]? then return some p
      if visiting.contains x || (← d.no.get).contains x then return none
      let p ← go (visiting.insert x)
      match p with
      | none => d.no.modify (·.insert x)
      | some proof => d.binaries.modify (·.insert x proof)
      return p

private def tryBinary (d : Driver) (x : Expr) (visiting : Std.HashSet Expr) : MetaM (Option Expr) :=
  tryBinaryAux 1000000000 d x visiting
/-- Bounded recursion implementing `binary?`; the first argument limits the depth. -/
def binaryAux? (recursionLimit : Nat) (d : Driver) (x : Expr) : MetaM (Option Expr) :=
  match recursionLimit with
  | 0 => throwError "recursion limit reached"
  | bound + 1 => do
    let n := (← d.binaries.get).size
    let p ← d.tryBinary x {}
    if n != (← d.binaries.get).size then
      d.no.set {}
      if p.isNone then return ← d.binaryAux? bound x
    return p

/-- A proof that `x` is `Binary`, if one is found within the fuel bound. -/
def binary? (d : Driver) (x : Expr) : MetaM (Option Expr) :=
  binaryAux? 1000000000 d x
end Driver

/-- The clause template for a comparison fact, at the logarithm level if `log` and the value level
otherwise, strict or not as the fact is. -/
def Fact.tmpl (f : Fact) (log : Bool) : Tmpl :=
  if f.rel == .lt then
    ⟨if log then ``Laws.L_ltRow else ``Laws.V_lt, #[f.x, f.y, f.pf]⟩
  else
    ⟨if log then ``Laws.L_leRow else ``Laws.V_le, #[f.x, f.y, f.le]⟩

/-- The clause template obtained by applying the lemma `name` to `args` as an upper or lower edge
for the variable `k`. -/
def edgeLaw (d : Driver) (k : Key) (up : Bool) (name : Name) (args : Array Expr) :
    MetaM Tmpl := do
  let f ← applyFact name args
  let f := if !up && f.rel == .eq then f.flipEq else f
  let y ← d.norm (f.other up)
  let f := if up then { f with x := k.nat, y } else { f with x := y, y := k.nat }
  return f.tmpl k.log

/-- The ceiling of the base-2 logarithm of `n`, equal to `0` for `n ≤ 1`. -/
def ceilLog (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- Clause templates bounding the ceiling logarithm of `x`, built from its comparison edges and its
syntactic form. -/
def clogLaws (d : Driver) (k : Key) (up : Bool) (x : Expr) : MetaM (Array Tmpl) := do
  let mut lifted := #[]
  for f in ← d.edges x up do
    lifted := lifted.push (← edgeLaw d k up ``Push.cLog #[f.x, f.y, f.le])
  let ls := lifted
  let one name args : MetaM _ := do return ls.push (← edgeLaw d k up name args)
  match form x with
  | .num n h => one ``C.num #[x, mkRawNatLit n, h, mkNatLit (ceilLog n), ok, ok]
  | .bin op a b =>
    match op with
    | .pow =>
      if rawNum? a == some 2 then one ``C.two #[b]
      else if up then one ``C.pow #[a, b] else return ls
    | .mini => one ``C.mini #[a, b]
    | .maxi => one ``C.maxi #[a, b]
    | .add =>
      if up then one ``C.add #[a, b]
      else return (← one ``C.addL #[a, b]).push (← edgeLaw d k up ``C.addR #[a, b])
    | .sub => if up then one ``C.sub #[a, b] else return ls
    | .mul => if up then one ``C.mul #[a, b] else return ls
    | .div => if up then one ``C.div #[a, b] else return ls
  | _ => if up then one ``C.self #[x] else return ls

/-- The base lower-bound clause for a variable, at the logarithm or value level. -/
def floorLaw (k : Key) : Tmpl :=
  ⟨if k.log then ``Laws.L_base else ``Laws.V_floor, #[k.nat]⟩

open Laws

/-- The structural clause templates for bounding the variable `k` in direction `up`, chosen by the
syntactic form of its expression. -/
def laws (d : Driver) (k : Key) (up : Bool) : MetaM (Array Tmpl) := do
  let z := k.nat
  let pick hi lo := if up then hi else lo
  let both a b c d := if k.log then pick a b else pick c d
  match form z with
  | .num n h =>
    let a := #[z, mkRawNatLit n, h]
    unless k.log do return #[⟨``V_num, a⟩]
    if n == 0 then
      return if up then #[⟨``L_zeroRow, #[z, h]⟩] else #[]
    let m := if up then ceilLog n else n.log2
    return #[⟨pick ``L_num_up ``L_num_lo, a ++ #[mkRawNatLit m, ok]⟩]
  | .clog x =>
    if k.log then clogLaws d k up x
    else return #[⟨pick ``V_clog_up ``V_clog_lo, #[x, z, nrfl z]⟩]
  | .bin op x y =>
    let a := #[x, y, z, nrfl z]
    match op with
    | .add => return #[⟨both ``L_add_up ``L_add_lo ``V_add_up ``V_add_lo, a⟩]
    | .sub => return #[⟨both ``L_sub_up ``L_sub_lo ``V_sub_up ``V_sub_lo, a⟩]
    | .mini => return #[⟨both ``L_min_up ``L_min_lo ``V_min_up ``V_min_lo, a⟩]
    | .maxi => return #[⟨both ``L_max_up ``L_max_lo ``V_max_up ``V_max_lo, a⟩]
    | .pow =>
      unless k.log do return #[]
      if rawNum? x == some 2 then
        return #[⟨pick ``L_powTwo_up ``L_powTwo_lo, #[y, z, nrfl z]⟩]
      let some (n, h) := num? y | return #[]
      if n == 0 then return #[← edgeLaw d k up ``expZero #[x, y, h]]
      return #[⟨pick ``L_powRow_up ``L_powRow_lo, a ++ #[mkRawNatLit n, h, ok]⟩]
    | .mul =>
      if k.log then return #[⟨pick ``L_mulRow_up ``L_mulRow_lo, a⟩]
      if let some (n, h) := num? y then
        return #[⟨pick ``V_mul_r_up ``V_mul_r_lo, a ++ #[mkRawNatLit n, h]⟩]
      if let some (n, h) := num? x then
        return #[⟨pick ``V_mul_l_up ``V_mul_l_lo, #[y, x, z, nrfl z, mkRawNatLit n, h]⟩]
      return #[]
    | .div =>
      if let some (0, h) := num? y then return #[← edgeLaw d k up ``divZero #[x, y, h]]
      if k.log then
        unless up do
          if let some bx ← d.binary? x then
            if let some by' ← d.binary? y then
              return #[⟨``L_div_exact, a ++ #[bx, by']⟩]
        return #[⟨pick ``L_div_up ``L_div_lo, a⟩]
      let some (n, h) := num? y | return #[]
      return #[⟨pick ``V_div_up ``V_div_lo, a ++ #[mkRawNatLit n, h, ok]⟩]
  | _ => return #[]

/-- State of clause collection: pending and seen bound demands, variable dependencies, and the
clauses gathered so far. -/
structure Book where
  /-- The array of pending bound demands, each a solver `Key` with a Boolean direction. -/
  todo : Array (Key × Bool) := #[]
  /-- The set of bound demands, as `Key` and Boolean pairs, that have already been seen. -/
  seen : Std.HashSet (Key × Bool) := {}
  /-- The dependency map sending each variable key to an array of keys. -/
  deps : Std.HashMap Key (Array Key) := {}
  /-- The clauses over keys, with their proofs, gathered so far. -/
  raws : Array Raw := #[]
  deriving Inhabited

/-- Records a demand for a bound on `k` in direction `up`, queueing it unless already seen. -/
def Book.ask (b : Book) (k : Key) (up : Bool) : Book :=
  let q := (k, up)
  if b.seen.contains q then b
  else { b with todo := b.todo.push q, seen := b.seen.insert q }

/-- Adds the clauses of the templates to the book, demanding the bounds their literals need and
recording dependencies of `root?`. -/
def Book.add (b : Book) (ts : Array Tmpl) (root? : Option Key := none) : MetaM Book := do
  let mut b := b
  let mut deps := #[]
  for t in ts do
    for r in ← templates t do
      for l in r.lits do
        for (k, i) in l.vec do
          unless root? == some k do
            b := b.ask k (i >= 0)
            deps := deps.push k
      b := { b with raws := b.raws.push r }
  if let some k := root? then
    let ks := deps
    b := { b with deps := b.deps.alter k (fun old => some (old.getD #[] ++ ks)) }
  return b

/-- Gathers clauses starting from `start` and the active facts, processing bound demands until none
remain. -/
def collect (d : Driver) (start : Array Tmpl) : MetaM Book := do
  let mut b ← Book.add {} start
  for f in d.active do
    b ← b.add #[f.tmpl true, f.tmpl false]
    if f.rel == .eq then b ← b.add #[f.flipEq.tmpl true, f.flipEq.tmpl false]
  let mut i := 0
  while i < b.todo.size do
    Core.checkSystem "oom"
    let (k, up) := b.todo[i]!
    let mut ts ← laws d k up
    for edge in ← d.edges k.nat up do
      ts := ts.push (edge.tmpl k.log)
    if !up then ts := ts.push (floorLaw k)
    b ← b.add ts (some k)
    i := i + 1
  return b

/-- An ordered list of variables together with the index assigned to each key. -/
structure OrderingData where
  /-- The ordered list of solver variables, initially containing only `one`. -/
  v : Vars := #[one]
  /-- The map assigning to each variable key its index in the ordering. -/
  idx : Std.HashMap Key Nat := {}
  deriving Inhabited

/-- Whether both a lower and an upper bound on `k` have been demanded. -/
def bothWays (b : Book) (k : Key) :=
  b.seen.contains (k, false) && b.seen.contains (k, true)

/-- Bounded recursion implementing `visit`; the first argument limits the depth. -/
def visitAux (recursionLimit : Nat) (b : Book) (o : OrderingData) (k : Key) : OrderingData :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if o.idx.contains k then o else
    let o := { o with idx := o.idx.insert k 0 }
    let o := (b.deps.getD k #[]).foldl (visitAux bound b) o
    ⟨o.v.push ⟨k.expr, !b.seen.contains (k, false), !bothWays b k⟩,
     o.idx.insert k o.v.size⟩

/-- Adds `k` to the variable ordering after visiting its dependencies, within a fixed fuel bound. -/
def visit (b : Book) (o : OrderingData) (k : Key) : OrderingData :=
  visitAux 1000000000 b o k
-- Order variables dependencies-first. Especially, try to put core parameters
-- (demanded both ways, cf. anchor in FM) early.
/-- Orders the demanded variables dependencies first, visiting those demanded in both directions
before the others. -/
def orderVars (b : Book) : OrderingData :=
  let initial := b.todo.foldl (fun o (k, _) => if bothWays b k then visit b o k else o) {}
  b.todo.foldl (fun o p => visit b o p.1) initial

/-- A failed search: the variables and the satisfying trail that serves as a countermodel. -/
structure Failure where
  /-- The ordered variables of the failed search. -/
  v : Vars
  /-- The satisfying trail of assignments that serves as a countermodel. -/
  tr : Trail

initialize registerTraceClass `hw.oom.engine

/-- Collects and compiles clauses from `start` and solves them, returning a refutation proof or a
countermodel. -/
def search (d : Driver) (start : Array Tmpl) : MetaM (Except Failure Expr) := do
  let b ← collect d start
  let ⟨v, idx⟩ := orderVars b
  trace[hw.oom.engine] "{v.size} vars, {b.raws.size} clauses"
  match ← FM.Forward.solve v (b.raws.map (compile v (fun k => idx[k]!))) with
  | .sat tr => return .error ⟨v, tr⟩
  | .unsat p => return .ok p

end
end OAI.NumberTheory.HeckeWeil.Flats.Oom
