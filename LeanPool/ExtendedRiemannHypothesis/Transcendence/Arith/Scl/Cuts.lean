/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl.Generate
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl.Search

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/

public meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Log
open Lean Search

/-- A signed quantity and index of its logarithm. -/
structure End where
  /-- Index of the variable being compared. -/
  x : Nat
  /-- Index of the logarithm of the signed variable. -/
  l : Nat
  /-- Whether the base variable is taken with negative sign. -/
  neg : Bool := false
  deriving Inhabited

/-- Construct the signed term corresponding to the endpoint. -/
def End.side (e : End) : Side :=
  if e.neg then .neg (.var e.x) else .var e.x

/-- Multiply a signed endpoint by the dyadic factor `2 ^ k`. -/
def swell (e : End) (k : Nat) : Side :=
  if k == 0 then e.side else .scale (1 <<< k) e.side

/-- Add the logarithm of the dyadic factor to the endpoint's logarithm. -/
def amount (e : End) (logTwo k : Nat) : Side :=
  if k == 0 then .var e.l else .add (.var e.l) (.scale k (.var logTwo))

/-- Lift a strict or weak comparison of positive scaled terms to a logarithmic comparison. -/
def compareRule (g : Edges) (v : Array Expr) (x y : End) (m n : Nat) (strict : Bool) : Rule :=
  let r := if strict then Rel.lt else Rel.le
  {
    guards := [.lt .zero x.side, ⟨r, swell x m, swell y n⟩]
    result := ⟨r, amount x g.logTwo m, amount y g.logTwo n⟩
    pf := .pure (Thunk.mk fun _ =>
      mkApp7 (mkConst (if strict then ``Rules.compareLt else ``Rules.compareLe))
        (toExpr g.binary) (toExpr x.neg) (toExpr y.neg)
        (mkRawNatLit m) (mkRawNatLit n) v[x.x]! v[y.x]!)
  }

open Simplex

/-- The two supported sources of multiplicative prices, dyadic powers and supplied literals. -/
inductive Shape
  | dyad (k : Int)
  | literal (term : Nat) (inverse : Bool)
  deriving Inhabited

/-- A multiplicative comparison price with the current estimate of its logarithm. -/
structure Price where
  /-- The numerator of the positive scaling ratio. -/
  m : Nat
  /-- The denominator of the positive scaling ratio. -/
  n : Nat
  /-- The signed numerator of the estimated log price. -/
  num : Int
  /-- The denominator of the estimated log price. -/
  den : Nat
  /-- The source of the price used when constructing its proof. -/
  shape : Shape
  deriving Inhabited

/-- Construct a dyadic price using the current tableau value of the logarithm of two. -/
def dyad (s : State) (k : Int) : Price :=
  let r := s.lp.t.rows[s.g.logTwo]!
  ⟨1 <<< k.toNat, 1 <<< (-k).toNat, k * r.value, r.d, .dyad k⟩

/-- Invert a price by exchanging scaling factors and negating the log estimate. -/
def Price.inv (q : Price) : Price :=
  ⟨q.n, q.m, -q.num, q.den, match q.shape with
   | .dyad k => .dyad (-k)
   | .literal t i => .literal t (!i)⟩

/-- Turn a rescaling price into a guarded proof rule between two signed endpoints. -/
def Price.rule (s : State) (x y : End) (q : Price) (strict : Bool) : Rule :=
  match q.shape with
  | .dyad k => compareRule s.g s.v x y k.toNat (-k).toNat strict
  | .literal i inv =>
    let l := if inv then Side.neg (.var i) else .var i
    let r := if strict then Rel.lt else Rel.le
    let v := s.v
    let b := toExpr s.g.binary
    { guards := [.lt .zero x.side, ⟨r, .scale q.m x.side, .scale q.n y.side⟩]
      result := ⟨r, .add (.var x.l) l, .var y.l⟩
      pf := .pure (Thunk.mk fun _ =>
        let m := mkRawNatLit q.m
        let n := mkRawNatLit q.n
        let cert :=
          if inv then mkApp4 (mkConst ``Rules.Scale.chargeInv) b n m Farkas.finishTrue
          else mkApp4 (mkConst ``Rules.Scale.charge) b m n Farkas.finishTrue
        mkAppN (mkConst (if strict then ``Rules.Scale.ratioLt else ``Rules.Scale.ratioLe))
          #[b, toExpr x.neg, toExpr y.neg, v[x.x]!, v[y.x]!, m, n, l.real v, cert]) }

/-- An ordered array of available rescaling prices. -/
abbrev Grid := Array Price

/-- Build the search grid by collecting dyadic and literal prices. -/
def grid (s : State) : Grid := Id.run do
  let mut extra := #[]
  let b := toExpr s.g.binary
  for e in s.v, i in [:s.v.size] do
    if !e.isAppOfArity ``Rules.Scale.K 3 || e.getArg! 0 != b then continue
    let .lit (.natVal m) := e.getArg! 1 | continue
    let .lit (.natVal n) := e.getArg! 2 | continue
    if m == 0 || n == 0 || m.log2 > 128 || n.log2 > 128 then continue
    if (m <<< n.log2) == (n <<< m.log2) then continue
    let r := s.lp.t.rows[i]!
    let q : Price := ⟨m, n, r.value, r.d, .literal i false⟩
    extra := (extra.push q).push q.inv
  let ds := (Array.range 129).map fun k : Nat => dyad s ((k : Int) - 64)
  if extra.isEmpty then return ds
  return (ds ++ extra).mergeSort fun x y => x.m * y.n ≤ y.m * x.n

/-- First index returning true if ordered; otherwise some transition. -/
@[specialize] def search (g : Grid) (f : Price → Bool) (a b : Nat) : Nat :=
  if _ : b ≤ a then a
  else
    let i := (a + b) / 2
    if f g[i]! then search g f a i
    else search g f (i + 1) b
termination_by b - a
decreasing_by all_goals omega

/-- The last grid index at which the scale is at most the specified ratio. -/
def lastLE (g : Grid) (a b : Nat) : Nat :=
  search g (fun q => a * q.n < q.m * b) 0 g.size - 1

/-- The first grid price whose log estimate reaches the predicted gap between two endpoints. -/
def firstPred (s : State) (g : Grid) (x y : End) : Nat :=
  let a := s.lp.t.rows[x.l]!
  let b := s.lp.t.rows[y.l]!
  let n := b.value * a.d - a.value * b.d
  let d := Int.ofNat (a.d * b.d)
  search g (fun q => n * q.den ≤ q.num * d) 0 g.size

/-- The signed difference of estimated log values after accounting for the price. -/
def logGap (s : State) (x y : End) (q : Price) : Int :=
  let a := s.lp.t.rows[x.l]!
  let b := s.lp.t.rows[y.l]!
  (a.value * b.d - b.value * a.d) * q.den + q.num * a.d * b.d

/-- Compare the two scaled terms by cross-multiplying their tableau magnitudes. -/
def linearCmp (s : State) (x y : End) (q : Price) : Ordering :=
  let a := s.lp.t.rows[x.x]!
  let b := s.lp.t.rows[y.x]!
  compare (a.value.natAbs * b.d * q.m) (b.value.natAbs * a.d * q.n)

/-- The current pass and grid for proposing logarithmic cuts. -/
structure Mode where
  /-- The search phase, controlling which comparisons are attempted. -/
  phase : Nat
  /-- The available scaling prices for the search phase. -/
  grid : Grid

/-- The search settings for processing a particular input inequality. -/
structure Params where
  /-- The phase and prices used to process this row. -/
  mode : Mode
  /-- The derivation rank of the row. -/
  rank : Nat
  /-- Additional priority assigned to cuts from this row. -/
  bonus : Nat := 0
  /-- Whether a strict comparison was already present in the input. -/
  strict : Bool := false

/-- Append the candidate comparison rule, assigning it a derivation rank and score. -/
def offer (s : State) (p : Params) (x y : End) (k : Price)
    (strict : Bool) (score : Nat) (acc : Array Cut) : Array Cut :=
  let rule := k.rule s x y strict
  acc.push ⟨{rule with rank := p.rank + 1}, score, true⟩

/-- Check for disagreement between k x ≤ y and its log lift. -/
def pair (s : State) (p : Params) (x y : End) (k : Price)
    (score : Nat) (acc : Array Cut) : Array Cut :=
  if x.x == y.x then acc else
  let ctl := linearCmp s x y k
  let d := logGap s x y k
  if d > 0 && ctl != .gt then offer s p x y k false score acc
  else if d == 0 && ctl == .lt then offer s p x y k true (if p.strict then score else score / 4) acc
  else if p.mode.phase == 0 then acc
  else if d < 0 && ctl != .lt then offer s p y x k.inv false score acc
  else if d == 0 && ctl == .gt then offer s p y x k.inv true (score / 4) acc
  else acc

/-- Read the sign information for a signed variable from its certified lower bound. -/
@[inline] def sign (s : State) (x : Nat) (neg : Bool) : Nat :=
  (s.bounds.lower x neg).elim 0 fun e => Bounds.sign e.num e.strict

/-- A signed term with a positive coefficient and a recorded sign bound. -/
structure Term where
  /-- The canonical variable index after resolving aliases. -/
  root : Nat
  /-- Whether the canonical variable is taken with negative sign. -/
  neg : Bool
  /-- The magnitude of the coefficient in the input form. -/
  c : Nat
  /-- The strength of the certified sign information for this term. -/
  strong : Nat

/-- Return the signed term and its log index if the search has a matching logarithm. -/
def Term.end? (s : State) (t : Term) : Option End :=
  (s.g.log[t.root]!).map fun l => ⟨t.root, l, t.neg⟩

/-- One side of a normalized input inequality with term counts for allocating coefficients. -/
structure Half where
  /-- The signed terms appearing on this side. -/
  terms : List Term := []
  /-- The count of terms that may require a positive share of the comparison budget. -/
  may : Nat := 0

/-- Split a sparse linear form into the two sides used by the log-cut search. -/
def sides (s : State) (f : Form) : Half × Half :=
  f.foldl go ({}, {})
where
  go (hs : Half × Half) (term : Nat × Int) : Half × Half :=
    let (x, c) := term
    if c == 0 then hs else
    let (xs, ys) := hs
    let u := sign s x (c < 0) -- makes contribution nonnegative
    let v := sign s x (c > 0)
    let m := xs.may + (if u == 0 then 1 else 0)
    let n := ys.may + (if v == 0 then 1 else 0)
    let a := s.lp.t.rows[x]!.value
    let xs := {xs with may := m}
    let ys := {ys with may := n}
    if a == 0 then (xs, ys)
    else if (a < 0) != (c < 0) then
      (⟨⟨s.aliases.root[x]!, a < 0, c.natAbs, v⟩ :: xs.terms, m⟩, ys)
    else
      (xs, ⟨⟨s.aliases.root[x]!, a < 0, c.natAbs, u⟩ :: ys.terms, n⟩)

/-- Allocate coefficient budget a between the terms. If the predicted
upper bounds on y_i/x, rounded up to grid points q_i, satisfy
sum c_i q_i ≤ a, this row is potentially in tropical conflict.
Distribute the remaining budget to get easier comparisons. -/
structure Plan where
  /-- The scaling prices and coefficients assigned to the comparison endpoints. -/
  pay : List (End × Price × Nat) := []
  /-- The numerator of the remaining coefficient budget. -/
  slack : Nat
  /-- The denominator used to express the remaining budget. -/
  den : Nat := 1

/-- Allocate prices to the terms in a row within the available coefficient budget. -/
def plan (s : State) (g : Grid) (x : End) (a : Nat) (ys : List Term) : Option Plan := do
  let mut p : Plan := { slack := a }
  for y in ys do
    let v ← y.end? s
    let q ← g[firstPred s g x v]?
    let left := p.slack * q.n
    let right := p.den * y.c * q.m
    guard (right ≤ left)
    p := ⟨(v, q, y.c) :: p.pay, left - right, p.den * q.n⟩
  return p

/-- Propose comparisons using individual grid prices and the remaining coefficient budget. -/
def precise (s : State) (p : Params) (x : End) (a : Nat) (ys : List Term)
    (t score : Nat) (acc : Array Cut) : Array Cut :=
  let g := p.mode.grid
  match ys with
  | [y] =>
    match y.end? s with
    | none => acc
    | some v =>
      let q := if a == y.c then dyad s 0 else g[lastLE g a y.c]!
      pair s p x v q score acc
  | _ =>
    match plan s g x a ys with
    | none => acc
    | some r =>
      r.pay.foldl (fun acc (v, q, c) =>
        let d := r.den * t * c
        let j := lastLE g (q.m * d + q.n * r.slack) (q.n * d)
        pair s p x v g[j]! score acc) acc

/-- First try a uniform allocation on a dyadic grid. -/
def octave (a b : Nat) : Int :=
  let k := (a.log2 : Int) - b.log2
  let l := if a <<< (-k).toNat < b <<< k.toNat then k - 1 else k
  min 64 (max (-64) l)

/-- Try a coarse dyadic allocation and fall back to the detailed allocation if necessary. -/
def focused (s : State) (p : Params) (x : End) (a : Nat) (ys : List Term)
    (t score : Nat) (acc : Array Cut) : Array Cut := Id.run do
  let mut coarse := true
  let mut shares := []
  for y in ys do
    let some v := y.end? s | coarse := false; continue
    let q := dyad s (octave a (t * y.c))
    if coarse && logGap s x v q < 0 then coarse := false
    shares := (v, q) :: shares
  let grade := if coarse then score else 35
  let mut acc := acc
  for (v, q) in shares.reverse do acc := pair s p x v q grade acc
  if !coarse then acc := precise s p x a ys t (score - 15) acc
  return acc

/-- Propose comparisons between the two sides of the row for the active phase. -/
def scan (s : State) (p : Params) (xs ys : Half) (acc : Array Cut) : Array Cut := Id.run do
  let mut acc := acc
  for x in xs.terms do
    let some u := x.end? s | continue
    let t := max 1 (ys.may - if x.strong == 0 then 1 else 0)
    if p.mode.phase == 0 then
      let score := (if t == 1 then 125 else 90) + (if x.strong >= 2 then 45 else 0) + p.bonus
      acc := focused s p u x.c ys.terms t score acc
    else
      let g := p.mode.grid
      for y in ys.terms do
        let some v := y.end? s | continue
        for d in [y.c, t * y.c] do
          acc := pair s p u v g[lastLE g x.c d]! (20 + p.bonus) acc
        if p.mode.phase >= 2 then
          for k in [0, 1, -1] do acc := pair s p u v (dyad s k) 15 acc
  return acc

/-- Process a bounded-size linear form, considering both directions when it is an equality. -/
def visit (s : State) (p : Params) (f : Form) (eq : Bool) (acc : Array Cut) : Array Cut :=
  if acc.size > 16000 || f.length < 2 || f.length > 12 then acc else
  let (xs, ys) := sides s f
  if xs.terms.isEmpty || ys.terms.isEmpty then acc else
  let acc := scan s p xs ys acc
  if eq then scan s p ys xs acc else acc

/-- Clip a threshold into [-64,64]; strictly if clipped downward.
The orientation is Lx ≥ k (or -Lx ≥ k). -/
def threshold (k : Int) (strict : Bool) : Option (Int × Bool) :=
  if k < -64 then none else if k > 64 then some (64, true) else some (k, strict)

/-- Read and round the logarithmic threshold inferred from a signed variable bound. -/
def fromX (s : State) (x : End) (upper : Bool) : Option (Int × Bool) := do
  let e ← s.bounds.lower x.x (x.neg != upper)
  let n := if upper then -e.num else e.num
  if n ≤ 0 then return ← none
  let a := if upper then e.den else n.toNat
  let b := if upper then n.toNat else e.den
  let k := (a.log2 : Int) - b.log2
  let u := a <<< (-k).toNat
  let v := b <<< k.toNat
  if u < v then threshold (k - 1) true else threshold k (e.strict || u != v)

/-- Rough bound on ±Lx / L2. -/
def fromL (s : State) (x : End) (upper : Bool) : Option (Int × Bool) := do
  let e ← s.bounds.lower x.l upper
  let neg := decide (e.num ≥ 0)
  let d ← s.bounds.lower s.g.logTwo neg
  let p := if neg then -d.num else d.num
  if p ≤ 0 then return ← none
  let n := e.num * d.den
  let p := p * e.den
  let k := n / p
  threshold k (e.strict || k * p != n)

/-- Transfer a certified threshold comparison between a log endpoint and the unit endpoint. -/
def sync (s : State) (x u : End) (upper : Bool) : State :=
  let a := if upper then x else u
  let b := if upper then u else x
  let tx := fromX s x upper
  let tl := fromL s x upper
  let code : Option (Int × Bool) → Int := fun p => p.elim (-200) fun (k, s) => 2 * k + s.toNat
  match compare (code tx) (code tl) with
  | .eq => s
  | .gt =>
    let (k, strong) := tx.get!
    -- a ≤ 2^-k b
    let rule := compareRule s.g s.v a b k.toNat (-k).toNat strong
    (s.infer {rule with rank := 10} none).2
  | .lt =>
    let (k, strong) := tl.get!
    let rule := compareRule s.g s.v b a (-k).toNat k.toNat (!strong)
    (s.infer {rule with rank := 10} none).2

/-- Propagate updated bounds for one variable between the value and logarithm layers. -/
def syncVar (u : End) (delta : Nat) (s : State) (t : Nat) : State := Id.run do
  let some l := s.g.log[t]! | return s
  if !(delta.testBit t || delta.testBit l) then return s
  if t == u.x || s.aliases.root[t]! != t then return s
  let neg := sign s t true == 2
  if !neg && sign s t false != 2 then return s
  let x := (⟨t, l, neg⟩ : End)
  let s := sync s x u false
  return sync s x u true

/-- Combine the original row and a certified residual bound into a new proof of the comparison. -/
def prLift (v : Array Expr) (p : Fact) (negEq : Bool)
    (residual target : Lit) (pf : Pf) : Pf :=
  let q := {lit := residual, pf : Fact}
  ⟨pf.deps ||| p.pf.deps, max pf.height p.pf.height + 1, Thunk.mk fun _ =>
    Farkas.fromFacts v #[(p, if negEq then -1 else 1), (q, 1)] (some (target, 1))⟩

/-- A variable index paired with its sign in the normalized linear form. -/
structure Signed where
  /-- Index of the underlying variable. -/
  x : Nat
  /-- Whether the variable occurs with negative sign. -/
  neg : Bool

/-- Convert the signed variable to the corresponding side expression. -/
def Signed.side (a : Signed) : Side :=
  if a.neg then .neg (.var a.x) else .var a.x

/-- Look up the logarithm of a nonconstant variable, excluding the unit and log two. -/
def endNonunit? (s : State) (x : Nat) (neg : Bool) : Option End :=
  if x == s.g.one || x == s.g.logTwo then none
  else (s.g.log[x]!).map fun l => ⟨x, l, neg⟩

/-- p (maybe flipped) says x ≤ y + z. Peel a comparison by
dropping z (if nonpositive) or absorbing into y at cost 2. -/
def peel (s : State) (p : Fact) (negEq : Bool) (x : End) (y z : Signed) : State := Id.run do
  let some y := endNonunit? s y.x y.neg | return s
  if x.x == y.x || sign s y.x (!y.neg) != 0 then return s
  let double := sign s z.x (!z.neg) == 0
  let k := double.toNat
  let strict := p.lit.strict
  let rule := compareRule s.g s.v x y 0 k strict
  if s.known.contains rule.result then return s
  let residual := Lit.le z.side (if double then y.side else .zero)
  let (some h, s) := s.prove? residual none | return s
  let [pos, target] := rule.guards | return s
  let (some hx, s) := s.prove? pos none | return s
  let q := prLift s.v p negEq residual target h
  return s.push {rule.fire [hx, q] with rank := p.rank + 1}

/-- Try isolating this head term on the positive side of a three-term relation. -/
def peelHead (s : State) (p : Fact) (negEq : Bool) (x y z : Signed) : State :=
  if sign s x.x (!x.neg) != 2 then s else
  match endNonunit? s x.x (!x.neg) with
  | none => s
  | some u => peel (peel s p negEq u y z) p negEq u z y

/-- Try each of the three terms as the head of a logarithmic comparison. -/
def peelAll (s : State) (p : Fact) (negEq : Bool) (x y z : Signed) : State :=
  let s := peelHead s p negEq x y z
  let s := peelHead s p negEq y z x
  peelHead s p negEq z x y

/-- Try deriving log comparisons from a low-ranked three-term input fact. -/
def peelFact (s : State) (i : Nat) : State :=
  let p := s.lp.assumptions[i - s.lp.t.n]!
  if p.rank > 2 then s else
  match s.lp.t.cons[i]!.form with
  | [(x, a), (y, b), (z, c)] =>
    if a.natAbs != 1 || b.natAbs != 1 || c.natAbs != 1 then s else
    let s := peelAll s p false ⟨x, a < 0⟩ ⟨y, b < 0⟩ ⟨z, c < 0⟩
    if p.lit.r == .eq then peelAll s p true ⟨x, a > 0⟩ ⟨y, b > 0⟩ ⟨z, c > 0⟩
    else s
  | _ => s

/-- Immediately scan incident facts and synchronize bounds following a new variable update. -/
def eager (delta new : Nat) (s : State) : State := Id.run do
  let scan := Search.gather s.lp.t.incident new delta
  let mut s := s
  if delta != 0 then
    let u : End := ⟨s.g.one, (s.g.log[s.g.one]!).get!, false⟩
    for t in [:s.g.log.size] do
      s := syncVar u delta s t
  let mut bs := scan
  for _ in [:s.lp.t.size] do
    if bs == 0 || s.lp.t.size > 8192 then break
    s := peelFact s (bs ^^^ (bs - 1)).log2
    bs := bs &&& (bs - 1)
  return s

/- Fourier–Motzkin, for cut generation. Look for interesting pairs
which occur together *after cancellation* across inequalities.
To choose eliminands we prioritize predicted-large variables,
and variables whose logarithm is unavailable.
-/

namespace Elim

/-- A normalized linear row used in candidate cut elimination. -/
structure Row where
  /-- The derivation rank carried by this candidate row. -/
  rank : Nat
  /-- Whether this row asserts a strict inequality. -/
  strict : Bool
  /-- The sparse integer linear form of the row. -/
  form : Form

/-- An elimination row with the magnitude of its leading coefficient. -/
structure Entry where
  /-- The magnitude of the coefficient of the selected variable. -/
  c : Nat
  /-- The row supplying that coefficient. -/
  row : Row

/-- Rows grouped by the sign of the leading variable's coefficient. -/
structure Bucket where
  /-- The rows whose leading coefficient is nonnegative. -/
  lo : List Entry := []
  /-- The rows whose leading coefficient is negative. -/
  hi : List Entry := []
  deriving Inhabited

/-- Working state for the bounded elimination pass. -/
structure Work where
  /-- Candidate rows grouped by leading variable and coefficient sign. -/
  buckets : Array Bucket
  /-- The accepted candidate rows accumulated so far. -/
  rows : Array Row := #[]
  /-- Keys of normalized rows seen by the search for deduplication. -/
  seen : Std.HashSet (Bool × Form) := ∅
  /-- The logarithmic cuts produced by the current pass. -/
  cuts : Array Cut

/-- Select the coefficient of a highest-priority variable in the form. -/
def lead (priority : Array Nat) (f : Form) : Nat × Int :=
  f.foldl (fun (i, c) (x, b) =>
    let j := priority[x]!
    if j >= i then (j, b) else (i, c)) (0, 0)

/-- Register a new bounded-size row, indexing its leading coefficient and looking for cuts. -/
def add (s : State) (mode : Mode) (priority : Array Nat)
    (bonus : Nat) (w : Work) (r : Row) : Work :=
  let len := r.form.length
  if len < 2 || len > 12 then w
  else if w.seen.contains (r.strict, r.form) then w
  else
    let p := {mode, rank := r.rank, strict := r.strict, bonus : Params}
    let (i, c) := lead priority r.form
    let e := {c := c.natAbs, row := r}
    { buckets := w.buckets.modify i fun b =>
          if c < 0 then {b with hi := e :: b.hi}
          else {b with lo := e :: b.lo}
      rows := w.rows.push r
      seen := w.seen.insert (r.strict, r.form)
      cuts := visit s p r.form false w.cuts }

/-- Divide the coefficients of a row by their greatest common divisor. -/
def reduce (f : Form) : Form :=
  let g := f.foldl (fun g p => g.gcd p.2.natAbs) 0
  if g <= 1 then f else f.map fun (i, c) => (i, c.tdiv g)

/-- Eliminate one leading variable by pairing opposite-sign rows within the search budget. -/
def step (s : State) (mode : Mode) (priority : Array Nat)
    (w : Work) (i : Nat) : Work :=
  let b := w.buckets[i]!
  if b.hi.isEmpty || b.lo.isEmpty || b.hi.length * b.lo.length > 12 then w else
  b.lo.foldl (fun w x => b.hi.foldl (fun w y =>
    let f := reduce (combine y.c x.c x.row.form y.row.form)
    if f.any (fun p => p.2.natAbs.log2 > 1024) then w else
      add s mode priority 20 w
        ⟨max x.row.rank y.row.rank, x.row.strict || y.row.strict, f⟩) w) w

/-- Order two logarithm variables by their current tableau values. -/
def smallerLog (s : State) (i j : Nat) : Bool :=
  let a := s.lp.t.rows[i]!
  let b := s.lp.t.rows[j]!
  a.value * b.d ≤ b.value * a.d

/-- Compare variables by their log estimates, placing the unit first and known logarithms ahead. -/
def smaller (s : State) (x y : Nat) : Bool :=
  if x == s.g.one then true
  else if y == s.g.one then false
  else
    match s.g.log[s.aliases.root[x]!]!, s.g.log[s.aliases.root[y]!]! with
    | none, none => true
    | none, _ => false
    | _, none => true
    | some i, some j => smallerLog s i j

/-- Assign each variable a rank in the elimination order. -/
def priorities (s : State) (n : Nat) : Array Nat := Id.run do
  let order := (Array.range n).mergeSort (smaller s)
  let mut p := Array.replicate n 0
  for i in [:n] do p := p.set! order[i]! i
  return p

/-- Generate candidate rows and cuts using the bounded elimination pass. -/
def run (s : State) (mode : Mode) (nf : Span.NF) (acc : Array Cut) : Work := Id.run do
  let n := nf.size
  let priority := priorities s n
  let mut w : Work := { buckets := Array.replicate n {}, cuts := acc }
  for f in s.lp.assumptions do
    if f.rank <= 3 && f.lit.r != .eq then
      w := add s mode priority 30 w
        ⟨f.rank, f.lit.strict, reduce (nf.reduce f.lit.form).form⟩
  for i in [:n] do w := step s mode priority w (n - 1 - i)
  return w

end Elim

/-- An optional cut generator receiving the current span and newly derived elimination rows. -/
abbrev More := State → Span.NF → Array Elim.Row → Array Cut → Array Cut

/-- Global fallback looking for severe discrepancies even on pairs
that do not occur together locally (e.g. they ought to be compared
after some cancellation involving a sum of logs).
Scan sorted by log to avoid a quadratic cost. -/
def severe (s : State) (mode : Mode) (acc : Array Cut) : Array Cut := Id.run do
  let mut ends := #[]
  for i in [:s.g.log.size] do
    let some j := s.g.log[i]! | continue
    if s.aliases.root[i]! != i then continue
    let v := s.lp.t.rows[i]!.value
    if v != 0 then ends := ends.push (⟨i, j, v < 0⟩ : End)
  ends := ends.mergeSort fun x y => Elim.smallerLog s x.l y.l
  let mut k := 0
  let mut best : End := default
  let unit := dyad s 0
  let gap := dyad s (-40)
  let ratio := dyad s (-8)
  let mut acc := acc
  for x in ends do
    for _ in [:ends.size] do
      let some y := ends[k]? | break
      if logGap s x y gap < 0 then break
      if k == 0 || linearCmp s y best unit == .gt then best := y
      k := k + 1
    if k > 0 && linearCmp s x best ratio != .gt then
      let score := if sign s x.x x.neg == 2 then 30 else 10
      acc := offer s {mode, rank := 2} x best ratio false score acc
  return acc

/-- Generate the logarithmic cuts for one phase, including late fallback scans. -/
def cuts (more : More) (s : State) (phase : Nat) (acc : Array Cut) : MetaM (Array Cut) := do
  let nf := Span.close s.span
  let mode := {phase, grid := grid s}
  let w := Elim.run s mode nf acc
  let mut acc := if phase == 0 then more s nf w.rows w.cuts else w.cuts
  for f in s.lp.assumptions do
    if f.rank > 3 then continue
    let raw := f.lit.form
    let p := { mode, rank := f.rank, strict := f.lit.strict : Params }
    let eq := f.lit.r == .eq
    acc := visit s p raw eq acc
  for x in [:nf.size] do
    acc := visit s ⟨mode, 0, 0, false⟩ (nf.diff x) true acc
  if phase >= 2 then
    acc := severe s mode acc
    for x in [:nf.size] do
      let f := [(x, -1), (s.g.one, 1)]
      -- choose sign so on opposing sides
      let f := if s.lp.t.rows[x]!.value < 0 then [(x, 1), (s.g.one, 1)] else f
      acc := visit s ⟨mode, 2, 0, false⟩ f false acc
  return acc

/-- The search plugin for eager synchronization and staged logarithmic cuts. -/
def plugin (more : More) : Search.Plugin := ⟨eager, cuts more⟩

end OAI.NumberTheory.Transcendence.Arith.Scl.Log
end

/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

public section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
theorem negLe (p : d < 0) (h : x ≤ y) : b ≤ a := by
  rw [← e, ← f]; exact mul_le_mul_of_nonpos_left h p.le
theorem negLt (p : d < 0) (h : x < y) : b < a := by
  rw [← e, ← f]; exact mul_lt_mul_of_neg_left h p
end

public meta section
open Lean Monomial Search Simplex

/-- Default data for the three components of a finite homomorphism record. -/
local instance : Inhabited Hom := ⟨⟨default, default, default⟩⟩

/-- A base term, its product by a family multiplier, and their certified relation. -/
structure Entry where
  /-- The index of the unscaled variable. -/
  x : Nat
  /-- The index of its scaled counterpart. -/
  y : Nat
  /-- The delayed proof that the indexed terms are related by the family multiplier. -/
  pf : Thunk Hom
  deriving Inhabited

/-- A collection of certified products with one common multiplier. -/
structure Family where
  /-- The index of the common multiplier. -/
  d : Nat
  /-- The pairs of base and scaled variables for that multiplier. -/
  entries : Array Entry
  deriving Inhabited

/-- Enumerate splits into keys for the multiplier and the term
it multiplies. -/
def splits : Key → List (Key × Key)
  | [] => [([], [])]
  | i :: is =>
    let s := splits is
    (s.map fun (a, b) => (a, i :: b)) ++
      s.filterMap (fun (a, b) => if b.head? == some i then none else some (i :: a, b))

/-- Collect the nontrivial common-multiplier families from the interned monomials. -/
def families (e : Env) (s : Gen.State) : Array Family := Id.run do
  let rs := baseReps e s 6
  let mut index : Std.HashMap Key Nat := ∅
  for i in [:rs.size] do index := index.insert rs[i]!.key i
  let mut fs := (Array.range rs.size).map fun i => ({d := i, entries := #[]} : Family)
  for y in [:rs.size] do
    let r := rs[y]!
    for (a, b) in splits r.key do
      if a.isEmpty then continue
      let some d := index[a]? | continue
      let some x := index[b]? | continue
      let h := Thunk.mk fun _ =>
        ({ x := rs[x]!.val, y := r.val, pf := join (Rep.mul e rs[d]! rs[x]!) r } : Hom)
      fs := fs.modify d fun f => {f with entries := f.entries.push ⟨x, y, h⟩}
  return fs.filter fun f => f.entries.size >= 2

/-- The unscaled and rescaled sides of a comparison with a proof relating them. -/
structure Half where
  /-- The linear combination of unscaled terms on this side. -/
  xs : Side := .zero
  /-- The linear combination of the corresponding scaled terms. -/
  ys : Side := .zero
  /-- The proof that the two combinations are related by the multiplier. -/
  pf : Thunk Hom

/-- Build the certified unscaled and scaled combinations for the terms of a selected sign. -/
def side (d : Expr) (f : Family) (w : Form) (neg : Bool) : Half :=
  w.foldl (fun acc (i, c) =>
    if (c < 0) != neg then acc else
    let n := c.natAbs
    let e := f.entries[i]!
    let h := if n == 1 then e.pf else Thunk.mk fun _ => e.pf.get.scale d n
    let x := Gen.coeff n (.var e.x)
    let y := Gen.coeff n (.var e.y)
    if acc.xs == .zero then ⟨x, y, h⟩
    else ⟨.add acc.xs x, .add acc.ys y, Thunk.mk fun _ => acc.pf.get.add d h.get⟩)
    {pf := Thunk.mk fun _ => Hom.zero d}

/-- `srcX` means w.X (else w.Y) should be nonnegative, or positive
if `strict`. Check the other list violates the corresponding bound. -/
def offer (s : State) (f : Family) (neg srcX : Bool)
    (w : Form) (strict : Bool) (score : Nat) (acc : Array Cut) : Array Cut :=
  if w.length < 2 then acc else
  let target := w.map fun (i, c) =>
    let e := f.entries[i]!
    ((if srcX then e.y else e.x), if neg then -c else c)
  if s.lp.t.holds target strict then acc else
  -- If srcY, violation gives ±w.X < 0, so use ∓w.X > 0.
  let flip := !srcX && !neg
  let d := s.v[f.d]!
  let l := side d f w (!flip)
  let r := side d f w flip
  let lt := if srcX then strict else !strict
  let rel := if lt then Rel.lt else Rel.le
  let g := if neg then Lit.lt (.var f.d) .zero else Lit.lt .zero (.var f.d)
  let rule := {
    guards := [g, ⟨rel, l.xs, r.xs⟩]
    result := if neg then ⟨rel, r.ys, l.ys⟩ else ⟨rel, l.ys, r.ys⟩
    rank := 2
    pf := .pure (Thunk.mk fun _ =>
      let lem := if neg then if lt then ``negLt else ``negLe
                 else if lt then ``posLt else ``posLe
      let x := l.pf.get
      let y := r.pf.get
      mkApp7 (mkConst lem) d x.x y.x x.y y.y x.pf y.pf)
  }
  acc.push ⟨rule, score, true⟩

/-- A pivot used to reduce into coordinates in a family of scaled terms. -/
structure Pivot where
  /-- The variable index eliminated by the pivot. -/
  x : Nat
  /-- The positive magnitude of the pivot coefficient. -/
  c : Nat
  /-- The normalized row associated with the pivot. -/
  row : Form

/-- Shift the variable indices by `k` while keeping all coefficients. -/
def move (k : Nat) (f : Form) : Form := f.map fun (i, c) => (i + k, c)

/-- Echelon reduction with row indices offset by k. In slots 0..k-1
we track the combination of generators. On success returns either
a new pivot (higher slots remain) or coordinates. -/
def project (k : Nat) (basis : Std.HashMap Nat Pivot) (f : Form) (steps : Nat := 24) :
    Option (Pivot ⊕ Form) :=
  if _ : steps = 0 then none
  else if f.length > 12 || f.any (fun p => p.2.natAbs.log2 > 1024) then none else
  match f.getLast? with
  | none => none
  | some (i, c) =>
    if i < k then some (.inr f)
    else
      let x := i - k
      match basis[x]? with
      | none => some (.inl ⟨x, c.natAbs, if c < 0 then scale (-1) f else f⟩)
      | some r => project k basis (Log.Elim.reduce (Simplex.combine r.c (-c) f r.row)) (steps - 1)
termination_by steps
decreasing_by omega

/-- Use the product family to project candidate rows and propose transported comparisons. -/
def scan (s : State) (nf : Span.NF) (rows : Array (List Log.Elim.Row))
    (f : Family) (neg srcX : Bool) (score : Nat) (work : Nat × Array Cut) :
    Nat × Array Cut := Id.run do
  let (n, acc) := work
  let mut n := n
  let k := f.entries.size
  let mut acc := acc
  let mut basis := ∅
  let mut heads := []
  n := n - k
  for e in f.entries, i in [:k] do
    let r := nf[if srcX then e.x else e.y]!
    match project k basis ((i, -Int.ofNat r.d) :: move k r.form) with
    | some (.inl p) =>
      basis := basis.insert p.x p
      heads := p.x :: heads
    | some (.inr w) =>
      -- linear relation, check both directions
      acc := offer s f neg srcX w false (score + 20) acc
      acc := offer s f neg srcX (scale (-1) w) false (score + 20) acc
    | none => pure ()
  for i in heads do
    for r in rows[i]! do
      if n == 0 || acc.size >= 16000 then return (n, acc)
      n := n - 1
      if let some (.inr w) := project k basis (move k r.form) then
        acc := offer s f neg srcX w r.strict score acc
  return (n, acc)

/-- Generate cuts from common-multiplier families within the projection budget. -/
def cuts (families : Thunk (Array Family)) : Log.More := fun s nf rows acc => Id.run do
  let mut acc := (30000, acc)
  let rows := rows.foldl (fun a r => match r.form.getLast? with
    | none => a
    | some (i, _) => a.modify i (r :: ·)) (Array.replicate nf.size [])
  for f in families.get do
    if acc.1 == 0 || acc.2.size >= 16000 then break
    let v := s.lp.t.rows[f.d]!.value
    if v != 0 then
      let neg := decide (v < 0)
      let score := if Log.sign s f.d neg == 2 then 200 else 100
      acc := scan s nf rows f neg true score acc
      acc := scan s nf rows f neg false score acc
  return acc.2

/-- Prepare the optional projection plugin after the expression generator has collected products.
-/
def setup (enabled : Bool) : Gen.M Log.More := do
  if !enabled || (← get).products.isEmpty then return fun _ _ _ a => a
  let e ← Env.mkM
  let s ← get
  return cuts (Thunk.mk fun _ => families e s)

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Project
