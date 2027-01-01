/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public meta import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Grains.Chain
public meta import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Parse

/-!
Tactic: signs of polynomials supported on scales. See Inv/Grains.lean.
-/

public meta section
namespace OAI.NumberTheory.EllipticRank.Grains
open Lean Meta OAI.NumberTheory.RankCircuits Cash Cash.Proof

/-- The application of the constant `n` to the arguments `as`. -/
def appl (n : Name) (as : Array Expr) := mkAppN (mkConst n) as
/-- The raw natural number literal expression. -/
def lit := mkRawNatLit

/-- A scale in a chain, with its expression, a proof of `1` bound, an exponent and a gap proof. -/
structure Tier where
  /-- The expression for the scale in this tier of the chain. -/
  x : Expr
  /-- The expression proving the bound by `1` for the scale `x`. -/
  one : Expr
  /-- The exponent `r` in the gap bound comparing the previous scale with `x`, zero by default. -/
  r : Nat := 0
  /-- Proof previous^r ≤ x -/
  gap : Expr := default
deriving Inhabited

/-- Tier 0 is the base, tier i+1 is atom i. -/
structure Chain where
  /-- The natural number identifying the base of the chain, which serves as tier zero. -/
  base : Nat
  /-- The array of tiers above the base, where tier `i+1` corresponds to atom `i`. -/
  tiers : Array Tier

/-- One less than the number of tiers in the chain. -/
def Chain.n (c : Chain) := c.tiers.size-1

/-- Register scale atoms first, in order. Extract proofs for chain steps. -/
def parseChain (pf : Expr) : Parse.M Chain := do
  let type ← inferType pf
  unless type.isAppOfArity ``Grain 2 do throwError "expected Grain b [(x,r),...] proof"
  let some b := Parse.lit? type.appFn!.appArg! | throwError "expected base (literal)"
  unless 2 ≤ b && b ≤ 10^15 do throwError "base should be 2..10^15"
  let mut ts := type.appArg!
  let mut prev : Tier :=
      { x := appl ``Proof.base #[lit b], one := appl ``Proof.b_one #[lit b,rflTrue] }
  let mut h := appl ``Proof.unpack #[lit b,ts,pf]
  let mut acc := #[prev]
  while ts.isAppOfArity ``List.cons 3 do
    let pr := ts.appFn!.appArg!
    ts := ts.appArg!
    unless pr.isAppOfArity ``Prod.mk 4 do throwError "expected (scale,gap)"
    let y := pr.appFn!.appArg!
    let some r := Parse.lit? pr.appArg! | throwError "expected literal gap"
    let atom ← Parse.atom (← (← read).reduce.prepare y)
    unless atom.p == Vec.var (Key.atom (acc.size-1)) do throwError "duplicate scale"
    let args := #[prev.x,y,lit r,ts,h]
    let gap := appl ``Proof.head args
    h := appl ``Proof.tail args
    prev := ⟨y,appl ``Proof.lower #[prev.x,y,lit r,prev.one,gap],r,gap⟩
    acc := acc.push prev
  unless ts.isAppOfArity ``List.nil 1 do throwError "expected scale list"
  return ⟨b,acc⟩

variable (c : Chain)

/-- Bounded recursion implementing `posMon`; the first argument limits the depth. -/
def posMonAux (recursionLimit : Nat) (k : Nat) : Build Expr :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if k == 0 then return mkConst ``Proof.eps_pos
    let (i,n,u) := Key.split k
    let t := c.tiers[i+1]!
    return appl ``Proof.pre_pos #[t.x,lit n,← monVal u,t.one,← posMonAux bound u]

/-- A proof that the monomial with key `k` is positive. -/
def posMon (k : Nat) : Build Expr :=
  posMonAux c 1000000000 k
/-- The fact that the term with monomial `k` and coefficient `r` is positive. -/
def posTerm (k : Nat) (r : Rat) : Cash.Fact :=
  ⟨⟨.one k r,.gt⟩,{ pf := do
    return appl ``Proof.pos #[coeffExpr r,← monVal k,← posMon c k,rflTrue] }⟩

/-- A degree together with a proof builder for a domination statement. -/
structure Dom where
  /-- The natural number degree attached to the domination statement. -/
  d : Nat
  /-- The builder producing a proof expression of the domination statement. -/
  pf : Build Expr
deriving Inhabited

/-- Bounded recursion implementing `dom?`; the first argument limits the depth. -/
def dom?Aux (recursionLimit : Nat) (s t : Nat) (i : Nat) : Option Dom :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    let x := c.tiers[i]!
    if s == 0 && t == 0 then return ⟨0, pure (appl ``Proof.nil #[x.x])⟩
    guard (i < c.n)
    let y := c.tiers[i+1]!
    let u := Key.count s i
    let v := Key.count t i
    let s := s-u*Key.atom i
    let t := t-v*Key.atom i
    let ⟨d,pf⟩ ← dom?Aux bound s t (i+1)
    guard (u ≤ v+d)
    let k := v+d-u
    return ⟨y.r*k, do
      return appl ``Proof.step #[x.x,y.x,lit y.r,x.one,y.gap,
        lit u,lit v,lit d,lit k,← monVal s,← monVal t,← pf,rflTrue]⟩

/-- Proof x^d*s ≤ t for previous-tier x. -/
def dom? (s t : Nat) (i := 0) : Option Dom :=
  dom?Aux c 1000000000 s t i
/-- The nonnegativity fact `t - base^k * s ≥ 0` derived from a domination of degree `d`. -/
def repay (s t : Nat) (h : Dom) (k : Nat) : Cash.Fact :=
  let a := Vec.one s (- ((c.base^k : Nat) : Rat))
  let b := Vec.one t 1
  ⟨⟨a+b,.ge⟩,{ pf := do
    return appl ``Proof.repay #[lit c.base,lit h.d,lit k,
      ← monVal s,← monVal t,← vl (a+b),c.tiers[0]!.one,
      ← h.pf,rflTrue,← addOk a b] }⟩

/-- The sum of an array of facts, zero if empty. -/
def plusAll (a : Array Cash.Fact) : Cash.Fact :=
  if a.isEmpty then .zero
  else a.foldl Cash.Fact.plus a[0]! (start := 1)

/-- Try proving a scale polynomial nonnegative (strictly if leftover positives).
Match negative terms against positive terms greedily. One dominating monomial can
pay off a large multiple (powers of base); use `dom?` and truncate exponent. -/
def sign? (p : Vec) : Option Cash.Fact := do
  let (pos,neg) := p.fold (fun (a,b) k r =>
    if 0 < r then (a.push (k,r),b) else (a,b.push (k,-r))) (#[],#[])
  let mut out := #[]
  let mut rest := pos.qsort (fun a b => a.1 < b.1)
  for (s,val) in neg.qsort (fun a b => a.1 > b.1) do
    let mut want := val
    for j in [:rest.size] do
      let (t,credit) := rest[j]!
      if credit <= 0 then continue
      let some h := dom? c s t | continue
      let k := min h.d (256 / c.base.log2)
      let w : Rat := (c.base ^ k : Nat)
      let pay := min credit (want/w)
      rest := rest.set! j (t,credit-pay)
      out := out.push ((repay c s t h k).scale pay)
      want := want-pay*w
      if want == 0 then break
    guard (want == 0)
  for (t,v) in rest do
    if 0 < v then out := out.push (posTerm c t v)
  return plusAll out

end OAI.NumberTheory.EllipticRank.Grains
