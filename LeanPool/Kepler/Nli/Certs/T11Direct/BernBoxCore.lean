/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.T11Direct.BernBoxCore — lane `t11-direct-20-close-w1` (2026-12-10).

Strictly ZERO-Mathlib (`Init` only) fast flat-box Bernstein certificate engine
for Wave P1b (`nliT11_1347067436`, `nliT11_6877738680`) and polynomial helpers.

Key memory & speed optimizations over `BernP1.BernBox`:
1. ZERO Mathlib imports (`Init` only): ~0.15 s startup and < 200 MB baseline RSS
   (vs 5.5 GB baseline RSS when importing Mathlib).
2. Replaces `O(d^2)` nested `ubElevateN` additions inside `listToUBBox` with
   direct `pascalRow d` binomial scaling + direct `List.zipWith` (same-length
   fast path) + zero-coefficient short-circuit.
3. Single-leaf `checkBoxLeaf` entry point so large trees (e.g. 26 leaves of
   `6877738680`) can be proved in 2-leaf zero-Mathlib shards at < 2 GB peak RSS.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/

module

@[expose] public section


namespace Kepler.Nli.T11Direct.BernBoxCore

/-- Recursive Horner representation of an `n`-variate polynomial over `Int`.
Definitionally identical to `Kepler.Text.TaylorSecond.NLI6.BernPoly.Poly`. -/
abbrev Poly : Nat → Type
  | 0 => Int
  | n + 1 => List (Poly n)

def pZero : {n : Nat} → Poly n
  | 0 => (0 : Int)
  | _ + 1 => []

def pConst : {n : Nat} → Int → Poly n
  | 0, c => c
  | _ + 1, c => [pConst c]

def pVar : {n : Nat} → Fin n → Poly n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.cases [pZero (n := n), pConst (n := n) 1] (fun j => [pVar j]) i

def listAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | a0 :: as, b0 :: bs => add a0 b0 :: listAdd add as bs

def pAdd : {n : Nat} → Poly n → Poly n → Poly n
  | 0, a, b => a + b
  | n + 1, a, b => listAdd (pAdd (n := n)) a b

def pNeg : {n : Nat} → Poly n → Poly n
  | 0, a => -a
  | n + 1, a => a.map (pNeg (n := n))

def pSub {n : Nat} (a b : Poly n) : Poly n :=
  pAdd a (pNeg b)

def listMul {α : Type} (z : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a0 :: as, b =>
    listAdd add (b.map (mul a0)) (z :: listMul z add mul as b)

def pMul : {n : Nat} → Poly n → Poly n → Poly n
  | 0, a, b => a * b
  | n + 1, a, b => listMul (pZero (n := n)) (pAdd (n := n)) (pMul (n := n)) a b

def pSq {n : Nat} (p : Poly n) : Poly n := pMul p p

def pLin {n : Nat} (a w : Int) (i : Fin n) : Poly n :=
  pAdd (pConst a) (pMul (pConst w) (pVar i))

def pDeltaX {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) : Poly n :=
  let s1 := pSub (pAdd (pAdd (pSub (pAdd x2 x3) x1) x5) x6) x4
  let s2 := pSub (pAdd (pAdd (pSub (pAdd x1 x3) x2) x4) x6) x5
  let s3 := pSub (pAdd (pAdd (pSub (pAdd x1 x2) x3) x4) x5) x6
  pSub (pSub (pSub (pSub
    (pAdd (pAdd (pMul (pMul x1 x4) s1) (pMul (pMul x2 x5) s2)) (pMul (pMul x3 x6) s3))
    (pMul (pMul x2 x3) x4)) (pMul (pMul x1 x3) x5)) (pMul (pMul x1 x2) x6)) (pMul (pMul x4 x5) x6)

def pDeltaX1 {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) : Poly n :=
  let s1 := pSub (pAdd (pAdd (pSub (pAdd x2 x3) x1) x5) x6) x4
  pAdd (pAdd (pSub (pSub (pAdd (pMul (pNeg x1) x4) (pMul x2 x5)) (pMul x3 x5)) (pMul x2 x6)) (pMul x3 x6))
    (pMul x4 s1)

def pIsZero : {n : Nat} → Poly n → Bool
  | 0, c => decide (c = 0)
  | n + 1, ps => ps.all (pIsZero (n := n))

def trimList {n : Nat} : List (Poly n) → List (Poly n)
  | [] => []
  | p :: ps =>
    let ps' := trimList ps
    if ps'.isEmpty && pIsZero p then [] else p :: ps'

def pTrim : {n : Nat} → Poly n → Poly n
  | 0, c => c
  | n + 1, ps => trimList (ps.map (pTrim (n := n)))

def pScale : {n : Nat} → Nat → Poly n → Poly n
  | 0, k, c => (k : Int) * c
  | n + 1, k, ps => ps.map (pScale (n := n) k)

/-! ## Fast Pascal-row singleton elevation -/

def nextPascalGo (prev : Nat) : List Nat → List Nat
  | [] => [prev]
  | y :: ys => (prev + y) :: nextPascalGo y ys

def nextPascalRow : List Nat → List Nat
  | [] => [1]
  | x :: xs => x :: nextPascalGo x xs

def pascalRow : Nat → List Nat
  | 0 => [1]
  | d + 1 => nextPascalRow (pascalRow d)

/-- Elevate a singleton unnormalized Bernstein coefficient `[c]` by degree `d`
in one direct pass using binomial coefficients `[C(d,0)*c, ..., C(d,d)*c]`. -/
def ubElevSingleton {α : Type} (scale : Nat → α → α) (d : Nat) (c : α) : List α :=
  (pascalRow d).map (fun k => if k == 1 then c else scale k c)

/-! ## Unnormalized Bernstein elevation & addition -/

def ubElevateStep {α : Type} (z : α) (add : α → α → α) (u : List α) : List α :=
  List.zipWith add (u ++ [z]) (z :: u)

def ubElevateN {α : Type} (z : α) (add : α → α → α) : Nat → List α → List α
  | 0, u => u
  | k + 1, u => ubElevateN z add k (ubElevateStep z add u)

def listUBAdd {α : Type} (z : α) (add : α → α → α) (u v : List α) : List α :=
  match u, v with
  | [], v => v
  | u, [] => u
  | u, v =>
    if u.length < v.length then
      List.zipWith add (ubElevateN z add (v.length - u.length) u) v
    else if v.length < u.length then
      List.zipWith add u (ubElevateN z add (u.length - v.length) v)
    else
      List.zipWith add u v

def ubAdd : {n : Nat} → Poly n → Poly n → Poly n
  | 0, a, b => a + b
  | n + 1, u, v => listUBAdd (pZero (n := n)) (ubAdd (n := n)) u v

/-! ## Single-pass 1D affine multiplication `(a + s) * evalListUB u s` -/

def ubMulAffineGo {α : Type} (add : α → α → α) (scale : Nat → α → α) (a : Nat) (prev : α) :
    List α → List α
  | [] => [scale (a + 1) prev]
  | x :: xs => add (scale a x) (scale (a + 1) prev) :: ubMulAffineGo add scale a x xs

def ubMulAffine {α : Type} (z : α) (add : α → α → α) (scale : Nat → α → α) (a : Nat) :
    List α → List α
  | [] => []
  | x :: xs =>
    if a == 0 then z :: x :: xs
    else scale a x :: ubMulAffineGo add scale a x xs

/-! ## Fast direct 1D power-to-Bernstein on dyadic interval `[a / m, (a + 1) / m]` -/

/-- Fast 1D power-to-Bernstein on `[a / m, (a + 1) / m]`:
uses `ubElevSingleton` (binomial scaling, zero nested `ubElevateN`) and direct
same-length `List.zipWith add`, plus zero-coefficient short-circuit. -/
def listToUBBoxFast {α : Type} (z : α) (isZero : α → Bool) (add : α → α → α)
    (scale : Nat → α → α) (conv : α → α) (a m : Nat) : List α → List α
  | [] => []
  | [c] => [conv c]
  | c :: q =>
    let bq := listToUBBoxFast z isZero add scale conv a m q
    let aff := ubMulAffine z add scale a bq
    if isZero c then aff
    else
      let d := bq.length
      let c' := if m == 1 then conv c else scale (m ^ d) (conv c)
      let bc := ubElevSingleton scale d c'
      List.zipWith add bc aff

def listToUBBoxDegFast {α : Type} (z : α) (isZero : α → Bool) (add : α → α → α)
    (scale : Nat → α → α) (conv : α → α) (a m d : Nat) : List α → List α
  | [] => []
  | p =>
    let b := listToUBBoxFast z isZero add scale conv a m p
    let gap := d + 1 - p.length
    if m == 1 || gap == 0 then b else b.map (scale (m ^ gap))

/-! ## Multivariate direct dyadic-subbox Bernstein conversion & checking -/

def pDegsOK : {n : Nat} → (Fin n → Nat) → Poly n → Bool
  | 0, _, _ => true
  | n + 1, degs, ps =>
    decide (ps.length - 1 ≤ degs 0) &&
    ps.all (pDegsOK (n := n) (fun i => degs i.succ))

def allDegsOK {n : Nat} : List (Poly n) → List (Fin n → Nat) → Bool
  | [], [] => true
  | p :: ps, dg :: dgs => pDegsOK dg p && allDegsOK ps dgs
  | _, _ => false

def polyToUBBoxFast : {n : Nat} → (Fin n → Nat × Nat) → (Fin n → Nat) → Poly n → Poly n
  | 0, _, _, c => c
  | n + 1, box, degs, ps =>
    let (a0, m0) := box 0
    listToUBBoxDegFast (pZero (n := n)) (pIsZero (n := n)) (ubAdd (n := n)) (pScale (n := n))
      (polyToUBBoxFast (n := n) (fun i => box i.succ) (fun i => degs i.succ))
      a0 m0 (degs 0) ps

def allPos : {n : Nat} → Poly n → Bool
  | 0, c => decide (0 < c)
  | n + 1, ps => (!ps.isEmpty) && ps.all (allPos (n := n))

def ubBoxCombFast {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (box : Fin n → Nat × Nat) : List (Nat × Nat) → Poly n
  | [] => pZero (n := n)
  | [(idx, w)] =>
    match ps[idx]?, degs[idx]? with
    | some p, some dg =>
      let b := polyToUBBoxFast box dg p
      if w == 1 then b else pScale w b
    | _, _ => pZero (n := n)
  | (idx, w) :: p2 :: rest =>
    let term := match ps[idx]?, degs[idx]? with
      | some p, some dg =>
        let b := polyToUBBoxFast box dg p
        if w == 1 then b else pScale w b
      | _, _ => pZero (n := n)
    ubAdd term (ubBoxCombFast ps degs box (p2 :: rest))

/-- Single-leaf checker (called in 2-leaf zero-Mathlib shards). -/
def checkLeaf {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (box : Fin n → Nat × Nat) (ws : List (Nat × Nat)) : Bool :=
  allPos (ubBoxCombFast ps degs box ws)

/-- Dyadic bisection tree with conic-combination leaves. -/
inductive BernTree (n : Nat) where
  | leaf (ws : List (Nat × Nat))
  | split (axis : Fin n) (left right : BernTree n)
  deriving Repr

/-- Update box coordinate `axis` without importing Mathlib `Function.update`. -/
def boxUpd {n : Nat} (box : Fin n → Nat × Nat) (axis : Fin n) (v : Nat × Nat) :
    Fin n → Nat × Nat :=
  fun i => if i = axis then v else box i

def boxLeft {n : Nat} (box : Fin n → Nat × Nat) (axis : Fin n) : Fin n → Nat × Nat :=
  let (a, m) := box axis
  boxUpd box axis (2 * a, 2 * m)

def boxRight {n : Nat} (box : Fin n → Nat × Nat) (axis : Fin n) : Fin n → Nat × Nat :=
  let (a, m) := box axis
  boxUpd box axis (2 * a + 1, 2 * m)

def unitBox (n : Nat) : Fin n → Nat × Nat := fun _ => (0, 1)

def checkBoxTree {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (box : Fin n → Nat × Nat) : BernTree n → Bool
  | .leaf ws => checkLeaf ps degs box ws
  | .split axis l r =>
    checkBoxTree ps degs (boxLeft box axis) l &&
    checkBoxTree ps degs (boxRight box axis) r

/-- Convenience 4D tuple-to-`Fin 4` helper (pure `Init`, zero Mathlib `Matrix`!). -/
def fin4 {α : Type} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

end Kepler.Nli.T11Direct.BernBoxCore
