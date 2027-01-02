/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Grains.Sign

/-!
Tactic: Fourier–Motzkin with scale coefficients. See Inv/Grains.lean.
Rows: a sparse polynomial proved zero, positive or nonnegative. Columns indexed
by external monomials (non-scale variables). To eliminate, try signing each
coefficient as needed; no completeness requirement.
-/

public meta section
namespace OAI.NumberTheory.EllipticRank.Grains
open Lean Meta OAI.NumberTheory.RankCircuits Cash Cash.Proof

namespace FM

/-- A row of the elimination: a `Cash.Fact`. -/
abbrev Row := Cash.Fact

variable (c : Chain)

/-- Bounded recursion implementing `ext`; the first argument limits the depth. -/
def extAux (recursionLimit : Nat) (k : Nat) : Nat :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    if k == 0 || Key.var k ≥ c.n then k else extAux bound (Key.split k).2.2

/-- Key restricted to non-scale variables. -/
def ext (k : Nat) : Nat :=
  extAux c 1000000000 k
/-- Checks that every monomial of the polynomial has zero external part. -/
def constantValue (p : Vec) : Bool :=
  p.fold (fun ok k _ => ok && ext c k == 0) true

/-- The distinct nonzero external monomials occurring in the polynomial. -/
def keys (p : Vec) : Array Nat :=
  p.fold (fun ks k _ =>
     let j := ext c k
     if j == 0 || ks.contains j then ks else ks.push j) #[]

/-- Remove a common scale monomial. -/
def reduce (f : Row) : Row := Id.run do
  if f.p.isZero then return f
  let mut k := 0
  for i in [:c.n] do
    let n := Key.count f.p.key i
    if n != 0 then
      let n := f.p.fold (fun e j _ => min e (Key.count j i)) n
      k := k + n * Key.atom i
  if k == 0 then return f
  let h := posTerm c k 1
  let p := f.p.fold (fun v j r => v + Vec.one (j-k) r) 0
  return { f with p, pf := do
    return appl ``Proof.reduce #[kindExpr f.kind,
      ← vl h.p,← vl p,← vl f.p,← h.pf,← f.pf,← mulOk h.p p] }

/-- Checks that the polynomial's size, degrees and coefficient bit lengths are within bounds. -/
def sane (p : Vec) : Bool :=
  p.size ≤ 500 && p.fold (fun ok k r => ok && Key.degree k < 2^28 &&
    r.num.natAbs.log2 < 8192 && r.den.log2 < 8192) true

/-- Try signing a pure-scale row in a way contradicting the premise. -/
def conflict? (f : Row) : Option Cert := do
  guard (constantValue c f.p)
  if f.p.isZero then
    guard (f.kind == .gt)
    return f.absurd
  if let some h := sign? c (-f.p) then
    if f.kind == .gt || h.kind == .gt then return (f.plus h).absurd
  if f.kind == .eq then
    let h ← sign? c f.p
    if h.kind == .gt then return ((f.scale (-1)).plus h).absurd
  none

/-- A row together with its coefficient on a column and the decided sign of that coefficient, if
any. -/
structure Entry where
  /-- The row, a sparse polynomial proved zero, positive or nonnegative, carried by this entry. -/
  f : Row
  /-- The vector `a` giving the coefficient of the row on the column being considered. -/
  a : Vec
  /-- none if undecided. Otherwise (neg?, proof for |coeff|). -/
  sign : Option (Bool × Row)

/-- Builds an entry, deciding the sign of the coefficient by trying it and its negation. -/
def entry (f : Row) (a : Vec) : Entry :=
  ⟨f,a,
    if let some h := sign? c a then some (false,h)
    else (sign? c (-a)).map (true,·)⟩

/-- The row `f` multiplied by `h`, skipping multiplication when `h` is the polynomial `1`. -/
def byRow (f h : Row) : Row :=
  if h.p == 1 then f else f.times h

/-- Cross-add rows with opposite coefficient sign directions. -/
def pair (x : Row × Row) (y : Row × Row) : Row :=
  if x.2.p == y.2.p then x.1.plus y.1
  else (byRow x.1 y.2).plus (byRow y.1 x.2)

/-- A row together with its entries, indexed by external monomial. -/
structure Marked where
  /-- The row, a sparse polynomial with a proved sign condition, that has been marked. -/
  f : Row
  /-- The hash map from external monomial index to the entry of the row on that column. -/
  entries : Std.HashMap Nat Entry

/-- Splits a row's polynomial by external monomial into coefficient entries. -/
def mark (f : Row) : Marked :=
  let cs : Std.HashMap Nat Vec := f.p.fold (fun cs k r =>
    let j := ext c k
    if j == 0 then cs else cs.alter j fun v => some (v.getD 0 + Vec.one (k-j) r)) {}
  ⟨f,cs.map fun _ a => entry c f a⟩

/-- Consider eliminating one column. Prefer using a signed pivot from an equation. -/
structure Bucket where
  /-- The natural number key identifying the column that this bucket considers for elimination. -/
  key : Nat
  /-- The list of all entries collected in this bucket, empty by default. -/
  all : List Entry := []
  /-- The optional pivot, a pair of rows preferably coming from a signed equation. -/
  pivot : Option (Row × Row) := none
  /-- The list of row pairs whose coefficient on the column is positive. -/
  pos : List (Row × Row) := []
  /-- The list of row pairs whose coefficient on the column is negative. -/
  neg : List (Row × Row) := []
  /-- A Boolean flag, false by default, marking the bucket as bad. -/
  bad : Bool := false

/-- A preference score of a pivot pair based on positivity of its sign proof and polynomial sizes.
-/
def strength (p : Row × Row) : Nat :=
  (if p.2.kind == .gt then 0 else 10000) + p.2.p.size * 10 + p.1.p.size

/-- Adds an entry to a column bucket, as a pivot candidate or a positive or negative row. -/
def Bucket.push (b : Bucket) (e : Entry) : Bucket :=
  let b := { b with all := e :: b.all }
  if let some (neg,h) := e.sign then
    if e.f.kind == .eq then
      let p := ((if neg then e.f.scale (-1) else e.f),h)
      if b.pivot.any (fun q => strength q ≤ strength p) then b
      else { b with pivot := some p }
    else
      let b := { b with bad := b.bad || (h.kind != Kind.gt) }
      if neg then { b with neg := (e.f,h) :: b.neg }
      else { b with pos := (e.f,h) :: b.pos }
  else { b with bad := true }

/-- The number of rows involved in eliminating the column of the bucket. -/
def Bucket.size (b : Bucket) : Nat :=
  if b.pivot.isSome then b.all.length else b.pos.length*b.neg.length

/-- The cost score used to choose which column to eliminate. -/
def Bucket.score (b : Bucket) : Int :=
  let deg : Int := min 4 (Key.degree b.key)
  if let some p := b.pivot then
    (if p.2.kind == .gt then -10 else 20000) + p.2.p.size - deg
  else
    (if b.bad then 20000 else 0) + 2*b.size - b.all.length - 3*deg

/-- Generate rows eliminating bucket column (may drop facts). -/
def Bucket.run (b : Bucket) : Array Row := Id.run do
  let mut a := #[]
  if let some (f,h) := b.pivot then
    for e in b.all do
      let r :=
        if e.a == -h.p then e.f.plus f
        else if e.a == h.p then e.f.plus (f.scale (-1))
        else (byRow e.f h).plus (f.timesEq (-e.a))
      a := a.push r
  else
    for x in b.pos do
      for y in b.neg do
        if x.1.p.size * y.1.p.size ≤ 400 then
          a := a.push (pair x y)
  return a

/-- The column bucket with the lowest score among all marked rows. -/
def pick (rows : Array Marked) : Option Bucket :=
  let bs : Std.HashMap Nat Bucket :=
    rows.foldl (fun m r => r.entries.fold
      (fun m k e => m.alter k fun b => some ((b.getD {key := k}).push e)) m) {}
  let ans := bs.fold (fun (best : Option (Int × Bucket)) _ b =>
    let s := b.score
    if best.any (fun (t,_) => t ≤ s) then best else some (s,b)) none
  ans.map Prod.snd

initialize registerTraceClass `grains.fm

/-- Repeatedly eliminate, testing for contradiction on pure-scale rows.
Search heuristic, avoiding e.g. recycling seen rows; can afford to lose constraints. -/
def run (fs : Array Row) (limit := 400) : CoreM (Option Cert) := do
  let mut seen : Std.HashSet (Vec × Bool × Bool) := {}
  let mut rows := #[]
  let mut fuel := limit + fs.size
  let mut todo := fs
  repeat
    for f in todo do
      Core.checkSystem "grains FM"
      if !(sane f.p) then continue
      let f := reduce c f
      let (p,r) := f.p.monic
      let p := if f.kind != .eq && r < 0 then -p else p
      let key := (p,f.kind == .eq,f.kind == .gt)
      if seen.contains key then continue
      seen := seen.insert key
      if constantValue c f.p then
        if let some cert := conflict? c f then return some cert
      else
        let f := f.memo (← mkFreshId)
        rows := rows.push (mark c f)
    fuel := fuel-todo.size
    let some b := pick rows | break
    trace[grains.fm] "rows {rows.size}, score {b.score}, cost {b.size}, fuel {fuel}"
    if b.size > fuel then break
    todo := b.run
    rows := rows.filter fun r => !r.entries.contains b.key
  return none

end FM
end OAI.NumberTheory.EllipticRank.Grains
