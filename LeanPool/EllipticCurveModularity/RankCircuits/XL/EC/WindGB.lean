/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Kron

/-!
# Small Nullstellensatz certificate search

A variant of Buchberger with separate inverse variables and nonzero targets.
Uses standard Gröbner ideas including product/chain criteria, sugar-style
ordering, packed monomials, and back-propagation through proof traces.
Heuristic; no correctness required (certificates checked separately).
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind.GB

/-- The monad of budgeted computations that may fail with an error message. -/
abbrev M := StateT Nat (Except String)

/-- Deducts `n` from the budget, failing if it is exhausted. -/
def spend (n : Nat) : M Unit := do
  let r ← get
  if n > r then throw "GB cost limit"
  set (r-n)

-- Pack grevlex monomials in radix 2^14:
--     degree * slot - little-endian powers.
/-- The number of variables, 32, supported by the packed monomials. -/
def vars : Nat := 32
/-- The number of bits, 14, per exponent digit. -/
def bits : Nat := 14
/-- The bit offset of the `i`-th exponent digit. -/
def pos (i : Nat) := bits*i
/-- The place value of the degree field in a packed monomial. -/
def slot := 1 <<< pos vars
/-- The bit mask of a single exponent digit. -/
def mask := (1 <<< bits) - 1
/-- The largest total degree allowed, 4095. -/
def degLimit := 4095
/-- The mask of the high bit of every exponent digit. -/
def hi := ((slot - 1) / mask) <<< (bits-1)
/-- The offset `slot <<< bits` used in digitwise subtraction of packed monomials. -/
def top := slot <<< bits

/-- The total degree of a packed monomial. -/
def deg (m : Nat) := (m + (slot-1)) >>> pos vars
/-- The exponent of variable `i` in a packed monomial. -/
def exp (m i : Nat) := ((top-m) >>> pos i) &&& mask
/-- The packed monomial of the single variable `i`. -/
def variableKey (i : Nat) := slot - (1 <<< pos i)

-- m divides n iff n's powers dominate m's. A negative digit
-- shows up in high bits.
/-- Whether the packed monomial `m` divides `n`. -/
def divides (m n : Nat) : Bool :=
  (((m + top) - n) &&& hi) == 0

/-- The least common multiple of two packed monomials. -/
def lcm (m n : Nat) : Nat :=
  -- t has digit 2^(bits-1) + n_i - m_i
  let t := m + (top + hi) - n
  let b := t &&& hi
  -- select positive parts n_i - m_i
  let a := t &&& (b - (b >>> (bits-1)))
  -- sum digits via modulo
  m + (((a % mask) <<< pos vars) - a)

/-- A polynomial term: a packed monomial with a rational coefficient. -/
structure T where
  /-- The packed monomial. -/
  m : Nat
  /-- The rational coefficient. -/
  c : Rat
deriving Inhabited, Repr

/-- The constant term 1. -/
def one : T := ⟨0,1⟩
/-- A polynomial as a list of terms. -/
abbrev P := List T

/-- The constant polynomial `k`. -/
def nat (k : Nat) : P := if k == 0 then [] else [⟨0,k⟩]
/-- The polynomial consisting of the variable `i`. -/
def atom (i : Nat) : P := [⟨variableKey i, 1⟩]
/-- The negation of a polynomial. -/
def neg (p : P) : P := p.map fun t => ⟨t.m, -t.c⟩

-- Coefficient guard.
/-- The bound `2^8192` on coefficient numerators and denominators. -/
def cap := 1 <<< 8192

/-- Fails if the numerator or denominator of `c` reaches the coefficient limit. -/
def check (c : Rat) : M Unit := do
  if cap ≤ c.num.natAbs || cap ≤ c.den then throw "GB coefficient limit"

/-- Bounded recursion implementing `merge`; the first argument limits the depth. -/
def mergeAux (recursionLimit : Nat) (a b acc : P) : M P :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    match a,b with
    | [],_ => return List.reverseAux acc b
    | _,[] => return List.reverseAux acc a
    | x::xs,y::ys =>
      if x.m == y.m then
        let c := x.c+y.c
        check c
        (mergeAux bound) xs ys (if c == 0 then acc else ⟨x.m,c⟩ :: acc)
      else if x.m > y.m then mergeAux bound xs b (x::acc)
      else mergeAux bound a ys (y::acc)

/-- Merges two ordered term lists, combining like terms, onto an accumulator. -/
def merge (a b acc : P) : M P :=
  mergeAux 1000000000 a b acc
/-- Budgeted addition of polynomials. -/
def add (a b : P) : M P := do
  spend (a.length + b.length)
  merge a b []

-- t nonzero.
/-- Multiplies a polynomial by a nonzero term, enforcing degree and coefficient limits. -/
def scale (p : P) (t : T) : M P := do
  spend p.length
  let mut out := []
  for x in p do
    let y := T.mk (x.m+t.m) (x.c*t.c)
    if deg y.m > degLimit then throw "GB degree limit"
    check y.c
    out := y :: out
  return out.reverse

/-- Bounded recursion implementing `multiplyAux`; the first argument limits the depth. -/
def multiplyAuxAux (recursionLimit : Nat) (p : P) (ys : Array T) (i n : Nat) : M P :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if n < 1 then return []
    if n == 1 then scale p ys[i]!
    else
      let k := n / 2
      add (← multiplyAuxAux bound p ys i k) (← multiplyAuxAux bound p ys (i+k) (n-k))

/-- Multiplies `p` by the terms of `ys` in the index range given by `i` and `n`. -/
def multiplyAux (p : P) (ys : Array T) (i n : Nat) : M P :=
  multiplyAuxAux 1000000000 p ys i n
/-- Budgeted polynomial multiplication, expanding over the shorter factor. -/
def mul (p q : P) : M P :=
  if p.length ≥ q.length then multiplyAux p q.toArray 0 q.length
  else multiplyAux q p.toArray 0 p.length

/-- Bounded recursion implementing `pow`; the first argument limits the depth. -/
def powAux (recursionLimit : Nat) (p : P) (n : Nat) : M P :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if n == 0 then return [one]
    if n == 1 then return p
    let q ← powAux bound p (n/2)
    let q ← mul q q
    if n%2 == 0 then return q else mul q p

/-- Budgeted polynomial power. -/
def pow (p : P) (n : Nat) : M P :=
  powAux 1000000000 p n
-- Proof is a list of prior rule multiples, plus possibly a single input equation.
/-- A polynomial with its sugar degree and the trace of how it was derived. -/
structure Row where
  /-- The polynomial. -/
  p : P
  /-- The sugar degree used for ordering. -/
  sugar : Nat
  /-- The index of the input equation it includes, if any. -/
  source : Option Nat := none
  /-- The multiples of earlier rules used in its derivation. -/
  steps : List (Nat × T) := []
deriving Inhabited

/-- A basis element: a row with its leading term, inverse leading coefficient and sugar defect. -/
structure Rule extends Row where
  /-- The leading term. -/
  hd : T
  /-- The inverse of the leading coefficient. -/
  inv : Rat
  /-- The sugar degree minus the degree of the leading monomial. -/
  defect : Nat
deriving Inhabited

/-- Makes a rule from a row with leading term `t`. -/
def insertRule (r : Row) (t : T) : Rule := ⟨r,t,t.c⁻¹, r.sugar - deg t.m⟩

/-- The current Gröbner basis with a priority order on its rules. -/
structure Base where
  /-- The rules in order of insertion. -/
  rules : Array Rule := #[]
  /-- The rule indices sorted by increasing defect. -/
  order : List Nat := []

/-- Adds a rule to the basis, keeping the order sorted by defect. -/
def Base.insert (B : Base) (r : Rule) : Base :=
  let i := B.rules.size
  -- in increasing defect, ties prefer earlier
  let k := B.order.findIdx (fun j => r.defect < B.rules[j]!.defect)
  ⟨B.rules.push r, B.order.take k ++ i :: B.order.drop k⟩

/-- Bounded recursion implementing `reduce`; the first argument limits the depth. -/
def reduceAux (recursionLimit : Nat) (B : Base) (headOnly : Bool) (r : Row) (acc : P) : M Row :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let x :: xs := r.p | return { r with p := acc.reverse }
    spend (B.rules.size/4+1)
    let hit := B.order.find? (fun j => divides B.rules[j]!.hd.m x.m)
    let hit := hit.filter (fun j => acc.isEmpty || B.rules[j]!.defect + deg x.m ≤ r.sugar)
    if let some j := hit then
      let y := B.rules[j]!
      let t := T.mk (x.m-y.hd.m) (-(x.c*y.inv))
      check t.c
      let p ← add xs (← scale y.p.tail t)
      (reduceAux bound) B headOnly {
        r with p
               steps := (j,t)::r.steps
               sugar := max r.sugar (y.defect + deg x.m)
      } acc
    else if headOnly then return r
    else reduceAux bound B headOnly { r with p := xs } (x::acc)

/-- Reduces a row modulo the basis, optionally only at its leading term. -/
def reduce (B : Base) (headOnly : Bool) (r : Row) (acc : P := []) : M Row :=
  reduceAux 1000000000 B headOnly r acc
-- Tasks
/-- The kind of a pending task: an input polynomial or an S-pair of two rules. -/
inductive Kind
| source (i : Nat)
| pair (older newer : Nat)

/-- A pending Buchberger task with its priority rank and least common multiple. -/
structure Task where
  /-- Which input or critical pair the task processes. -/
  kind : Kind
  /-- The priority rank. -/
  rank : Nat
  /-- The least common multiple monomial used to break ties. -/
  lcm : Nat

/-- Orders tasks by rank, then by least common multiple. -/
def Task.le (x y : Task) := if x.rank == y.rank then decide (x.lcm ≤ y.lcm) else decide
    (x.rank ≤ y.rank)

/-- The critical-pair tasks of a new rule with the basis, pruned by the product and chain criteria.
-/
def pairTasks (B : Base) (x : Rule) : M (List Task) := do
  spend (2*B.rules.size)
  let mut pool := []
  for j in B.order do
    let m := B.rules[j]!.hd.m
    let l := lcm m x.hd.m
    pool := (l,j,l == m + x.hd.m) :: pool
  -- stable sort by lcm, ties prefer coprime
  pool := pool.reverse.mergeSort fun (l,_,free) (k,_,free') =>
    if l == k then free || !free' else decide (l < k)
  let mut minimal := []
  let mut out := []
  for (l,j,free) in pool do
    spend (minimal.length/4)
    unless minimal.any (divides · l) do
      minimal := l::minimal
      unless free do
        let defect := max x.defect B.rules[j]!.defect
        out := { kind := .pair j B.rules.size, rank := 2*deg l + defect, lcm := l } :: out
  return out.mergeSort Task.le

/-- Builds the row for a task, returning `none` when the pair can be discarded. -/
def prepare (B : Base) (sources : Array Row) (t : Task) : M (Option Row) := do
  spend (1+B.rules.size/2)
  match t.kind with
  | .source i => return some sources[i]!
  | .pair i j =>
    let a := B.rules[i]!
    let b := B.rules[j]!
    let l := t.lcm
    for k in [j+1:B.rules.size] do
      let m := B.rules[k]!.hd.m
      if divides m l && lcm m a.hd.m < l && lcm m b.hd.m < l then return none
    if deg l > degLimit then throw "GB degree limit"
    let u := T.mk (l-a.hd.m) a.inv
    let v := T.mk (l-b.hd.m) (-b.inv)
    let p ← add (← scale a.p.tail u) (← scale b.p.tail v)
    return some {
      p
      sugar := deg l + max a.defect b.defect
      steps := [(i,u),(j,v)]
    }

/-- A successful search: the basis, the target index and its reduced row. -/
structure Found where
  /-- The final basis. -/
  base : Base
  /-- The index of the target that was hit. -/
  index : Nat
  /-- The row recording the reduction of that target. -/
  hit : Row

/-- Bounded recursion implementing `search`; the first argument limits the depth. -/
def searchAux (recursionLimit : Nat) (B : Base) (sources : Array Row) (targets : Array Row)
    (todo : List Task) : M Found :=
  match recursionLimit with
  | 0 => throw "recursion limit reached"
  | bound + 1 => do
    let t :: todo := todo | throw "GB exhausted (not obviously inconsistent)"
    match ← prepare B sources t with
    | none => searchAux bound B sources targets todo
    | some r =>
      let r ← reduce B false r
      match r.p with
      | [] => searchAux bound B sources targets todo
      | h::_ =>
        let x := insertRule r h
        let B' := B.insert x
        -- Check whether any target now reduces to zero.
        let mut next := #[]
        let mut win := none
        for g in targets do
          let g ← if divides h.m g.p.head!.m then reduce B' true g else pure g
          if g.p.isEmpty then
            win := some (Found.mk B' next.size g)
            break
          next := next.push g
        match win with
        | some w => return w
        | none =>
          spend (todo.length/4)
          (searchAux bound) B' sources next (todo.merge (← pairTasks B x) Task.le)

/-- Runs the Buchberger loop on the pending tasks until one of the targets is certified. -/
def search (B : Base) (sources : Array Row) (targets : Array Row) (todo : List Task) : M Found :=
  searchAux 1000000000 B sources targets todo
/-- Bounded recursion implementing `sumAux`; the first argument limits the depth. -/
def sumAuxAux (recursionLimit : Nat) (ps : Array P) (i n : Nat) : M P :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if n == 0 then return []
    if n == 1 then return ps[i]!
    let k := n / 2
    add (← sumAuxAux bound ps i k) (← sumAuxAux bound ps (i+k) (n-k))

/-- Sums the polynomials of `ps` in the index range given by `i` and `n`. -/
def sumAux (ps : Array P) (i n : Nat) : M P :=
  sumAuxAux 1000000000 ps i n
/-- The sum of a list of polynomials. -/
def collect (ps : List P) := sumAux ps.toArray 0 ps.length

/-- Propagates the coefficient `c` of a row back to the rules used in its derivation. -/
def back (r : Row) (c : P) (a : Array (List P)) : M (Array (List P)) := do
  if c.isEmpty then return a
  let mut b := a
  for (j,t) in r.steps do
    let f ← scale c t
    b := b.modify j (f :: ·)
  return b

/-- Back-propagates through the proof trace to get the cofactor of each input equation. -/
def traceHit (count : Nat) (w : Found) : M (Array P) := do
  let mut out := Array.replicate count []
  let n := w.base.rules.size
  let mut a ← back w.hit [one] (Array.replicate n [])
  for i in [:n] do
    let j := n-i-1
    let r := w.base.rules[j]!
    let c ← collect a[j]!
    if let some k := r.source then
      out := out.set! k c
    a ← back r.toRow c (a.set! j [])
  return out

/--
Inputs f equalities, h nonzeros. Output j, c such that

`h[j] + ∑ c[i] * f[i] = 0`

as polynomial identity upon replacing extra variables from `n` on by `1/h[i]`.
-/
def solve (n : Nat) (f h : Array P) : M (Nat × Array P) := do
  if n+h.size > vars then throw "too many GB variables"
  if let some j := h.findIdx? List.isEmpty then
    return (j, Array.replicate f.size [])
  let mut sources := #[]
  for i in [:f.size] do
    if let some t := f[i]!.head? then
      sources := sources.push { p := f[i]!, sugar := deg t.m, source := some i }
  for i in [:h.size] do
    if h[i]!.head!.m != 0 then
      let p ← add (← mul h[i]! (atom (n+i))) (neg [one])
      sources := sources.push { p, sugar := deg p.head!.m + 3 }
  let targets := h.map fun p => { p, sugar := deg p.head!.m }
  let todo := (List.range sources.size).map fun i =>
    let l := sources[i]!.p.head!.m
    { kind := .source i, rank := deg l + sources[i]!.sugar, lcm := l }
  let w ← search {} sources targets (todo.mergeSort Task.le)
  return (w.index, ← traceHit f.size w)

end Wind.GB
end OAI.NumberTheory.RankCircuits.XL.EC
