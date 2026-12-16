/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.PairExpr

/-!
# C-B1 arithmetic core: outward-rounded fixed-point balls (computational part)

Core Lean only (the only import is `QStab.Stage2.PairExpr`, which is core-only), so that kernel replay
(`decide +kernel`) measures the certificate itself.

A ball `⟨M, R, ok⟩ : B` denotes, when `ok = true`, the closed interval with midpoint `m = (M - 2^128) / 2^64`
and radius `r = R / 2^64` (`ok = false` means "no information"; see `QStab.Cert.Pair.Bmem` in `BallSound.lean`).
Writing `O = 2^128` (`B.cO`) and `S = 2^64` (`B.cS`), the offset `O` lets `Nat` represent signed midpoints
`m ≥ -S`.

All operations are sound for EVERY input ball (AI-assisted design audit, §4.1):
* every saturating `Nat.sub` whose true value could be negative has its residual (the reversed `Nat.sub`, which
  is `0` in the non-saturating case) folded into the radius;
* every rounding error of a division/shift is bounded by a few ulps and absorbed by the outward radius (for a
  signed midpoint the floor may round either way, e.g. `B.ofRat (-1) 3` rounds a negative midpoint up);
* the inverse is the symmetric enclosure: BOTH midpoint `m/(m²-r²)` and radius `r/(m²-r²)` (§4.3), valid when
  `r < |m|` (`B.invV`);
* the square root uses seven `Nat` Newton steps whose result is NOT trusted: the error is bounded a posteriori
  (`e = ⌊|N - s²| / s⌋ + 1`), valid when `r < m` and `s > 0` (`B.sqrtV`).

Each operation comes in a raw form `opR` computing `M, R` and storing a flag `k` supplied by the caller (used by the
jets of `Jet.lean`, which track validity per jet), and a checked form `op` (`ballArith`) whose flag is the
conjunction of the input flags and of the validity condition. Raw forms are sound for the unconditional
membership `|x - m| ≤ r` (`BallSound.lean`); the conditional `Bmem` is only claimed for checked forms.

Kernel-cost notes (see `scratch/cb1a`): only `Nat` primitives (`Nat.add/sub/mul/div/mod/shiftLeft/shiftRight/beq/
blt`) are used on the hot path; no `let` (repeated subterms are shared by the kernel's whnf cache); Booleans are
combined with `band`/`bsel` (`Bool.casesOn`), which are cheaper in the kernel than `&&`/`cond`; `band x y`
scrutinises `x` first and `y` only when `x = true` (`band false y` never evaluates `y`); evaluated flags are
cached by the kernel.
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-- Boolean conjunction via `Bool.casesOn` (cheaper in the kernel than `&&`): `x` is scrutinised first, `y` only
when `x = true`. -/
def band (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x false (Bool.casesOn (motive := fun _ => Bool) y false true)

/-- `bif c then t else e`, via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α := Bool.casesOn (motive := fun _ => α) c e t

/-- A ball: offset midpoint `M` (`m = (M - 2^128) / 2^64`), radius `R` (`r = R / 2^64`), and a validity flag
(`ok = false` means "no information", e.g. the inverse of a ball containing `0`). -/
structure B where
  /-- offset midpoint: `m = (M - 2^128) / 2^64` -/
  M : Nat
  /-- radius: `r = R / 2^64` -/
  R : Nat
  /-- `false` = no information -/
  ok : Bool

namespace B

/-- `O = 2^128`. -/
def cO : Nat := 340282366920938463463374607431768211456

/-- `2O = 2^129`. -/
def cO2 : Nat := 680564733841876926926749214863536422912

/-- `O² + O·S = 2^256 + 2^192`. -/
def cC : Nat := 115792089237316195429848086744074588617105774088848230455559939452377164152832

/-- `2O² + O·S = 2^257 + 2^192`. -/
def cC2 : Nat := 231584178474632390853419071752762496470375758754488794495017523460290293792768

/-- `S = 2^64`. -/
def cS : Nat := 18446744073709551616

/-- The exact zero ball. -/
def zero : B := ⟨cO, 0, true⟩

/-- `R = 0 ∧ M = O`: the ball is the exact point `0` (the flag is not inspected). -/
def isZ0 (a : B) : Bool := bsel (Nat.beq a.R 0) (Nat.beq a.M cO) false

/-- `|M - O|`, i.e. `|m| · 2^64`. -/
def am (a : B) : Nat := Nat.add (Nat.sub a.M cO) (Nat.sub cO a.M)

/-! ## Constants -/

/-- Outward-rounded ball of the rational `n / d` (for `d = 0` it contains `0 = n / 0`).
With `x = |n| · 2^64`, `q = ⌊x / d⌋`: midpoint `±q`, radius `1` ulp if inexact; the residual of the saturating
`O - q` (negative `n`) is folded into the radius. -/
def ofRat (n : Int) (d : Nat) : B :=
  match n with
  | Int.ofNat k =>
    ⟨Nat.add cO (Nat.div (Nat.shiftLeft k 64) d), bsel (Nat.beq (Nat.mod (Nat.shiftLeft k 64) d) 0) 0 1, true⟩
  | Int.negSucc k =>
    ⟨Nat.sub cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d),
      Nat.add (bsel (Nat.beq (Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d) 0) 0 1)
        (Nat.sub (Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d) cO), true⟩

/-! ## Raw operations (flag supplied by the caller) -/

/-- Sum, exact: `M = Ma + Mb - O` (saturating), the residual `O - (Ma + Mb)` is added to the radius. -/
def addR (a b : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add a.M b.M) cO, Nat.add (Nat.add a.R b.R) (Nat.sub cO (Nat.add a.M b.M)), k⟩

/-- Negation, exact: `M = 2O - Ma` (saturating), residual `Ma - 2O` added to the radius. -/
def negR (a : B) (k : Bool) : B :=
  ⟨Nat.sub cO2 a.M, Nat.add a.R (Nat.sub a.M cO2), k⟩

/-- Product. With `P = Ma·Mb + O² + O·S` and `Q = (Ma + Mb)·O` (so `(P - Q)/S² - O/S = ma·mb`):
midpoint `⌊(P - Q)/S⌋` (saturating), radius `⌊((am a)·Rb + ((am b) + Rb)·Ra)/S⌋ + 3 + ⌊(Q - P)/S⌋`, all in
integer units `2⁻⁶⁴` (`am a = |Ma - O| = S·|ma|`). In real terms this is
`|xy - ma mb| ≤ |ma| rb + (|mb| + rb) ra` with `ra = Ra/S`, `rb = Rb/S`, plus one ulp for each floor and one for the
saturation residual. -/
def mulR (a b : B) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a.M b.M) cC) (Nat.shiftLeft (Nat.add a.M b.M) 128)) 64,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (am a) b.R) (Nat.mul (Nat.add (am b) b.R) a.R)) 64) 3)
      (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 128) (Nat.add (Nat.mul a.M b.M) cC)) 64), k⟩

/-- Fused `x₁ y₁ + x₂ y₂` with one rounding (the derivative of a product). With
`P = M₁N₁ + M₂N₂ + 2O² + O·S` and `Q = (M₁ + N₁ + M₂ + N₂)·O`: midpoint `⌊(P - Q)/S⌋` (saturating), radius
`⌊((am x₁)·R(y₁) + ((am y₁) + R(y₁))·R(x₁) + (am x₂)·R(y₂) + ((am y₂) + R(y₂))·R(x₂))/S⌋ + 3 + ⌊(Q - P)/S⌋`, all in
integer units `2⁻⁶⁴` (`am x = |M - O| = S·|m|`; AI-assisted audit QS-R2-5). -/
def dot2 (x1 y1 x2 y2 : B) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul x1.M y1.M) (Nat.mul x2.M y2.M)) cC2)
      (Nat.shiftLeft (Nat.add (Nat.add x1.M y1.M) (Nat.add x2.M y2.M)) 128)) 64,
    Nat.add
      (Nat.add (Nat.shiftRight
        (Nat.add (Nat.add (Nat.mul (am x1) y1.R) (Nat.mul (Nat.add (am y1) y1.R) x1.R))
          (Nat.add (Nat.mul (am x2) y2.R) (Nat.mul (Nat.add (am y2) y2.R) x2.R))) 64) 3)
      (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add (Nat.add x1.M y1.M) (Nat.add x2.M y2.M)) 128)
        (Nat.add (Nat.add (Nat.mul x1.M y1.M) (Nat.mul x2.M y2.M)) cC2)) 64), k⟩

/-- Validity of the inverse: `r < |m|` (so the ball does not contain `0`). -/
def invV (a : B) : Bool := Nat.blt a.R (am a)

/-- `D = A² - R²` with `A = |M - O|` (the denominator of the inverse, in units `S²`). -/
def invD (a : B) : Nat := Nat.sub (Nat.mul (am a) (am a)) (Nat.mul a.R a.R)

/-- Inverse (symmetric enclosure, valid when `invV a`): with `p = M - O`, `n = O - M` (saturating, one of them
`0`): midpoint `O + ⌊p·O/D⌋ - ⌊n·O/D⌋` (i.e. `m/(m² - r²)`; saturating, residual folded), radius
`⌊R·O/D⌋ + 3` (i.e. `r/(m² - r²)`). -/
def invR (a : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 128) (invD a)))
      (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 128) (invD a)),
    Nat.add (Nat.add (Nat.div (Nat.shiftLeft a.R 128) (invD a)) 3)
      (Nat.sub (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 128) (invD a))
        (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 128) (invD a)))), k⟩

/-- One Newton step for `√N` (not trusted). -/
def nstep (N x : Nat) : Nat := Nat.shiftRight (Nat.add x (Nat.div N x)) 1

/-- Seven Newton steps for `√N` from `2^64` (not trusted: the error is bounded a posteriori). -/
def newton (N : Nat) : Nat :=
  nstep N (nstep N (nstep N (nstep N (nstep N (nstep N (nstep N cS))))))

/-- `N = (M - O)·S` (so that `√N = √m · S`). -/
def sqrtN (a : B) : Nat := Nat.shiftLeft (Nat.sub a.M cO) 64

/-- A posteriori Newton error bound `⌊|N - s²| / s⌋ + 1 ≥ |√N - s|` (for `s > 0`). -/
def sqrtE (s N : Nat) : Nat :=
  Nat.add (Nat.div (Nat.add (Nat.sub (Nat.mul s s) N) (Nat.sub N (Nat.mul s s))) s) 1

/-- Validity of the square root: `r < m` (`R < M - O`) and the Newton value `s` is positive. -/
def sqrtV (a : B) : Bool := band (Nat.blt a.R (Nat.sub a.M cO)) (Nat.blt 0 (newton (sqrtN a)))

/-- Square root (valid when `sqrtV a`). With `p = M - O`, `s ≈ √N` (Newton), `e = sqrtE s N`: midpoint `s`,
radius `⌊R (s + e) / (2p - R)⌋ + 1 + e` (`|√x - √m| ≤ r/(√m + √(m - r)) ≤ r √m / (2m - r)`). -/
def sqrtR (a : B) (k : Bool) : B :=
  ⟨Nat.add cO (newton (sqrtN a)),
    Nat.add (Nat.add (Nat.div (Nat.mul a.R (Nat.add (newton (sqrtN a)) (sqrtE (newton (sqrtN a)) (sqrtN a))))
        (Nat.sub (Nat.add (Nat.sub a.M cO) (Nat.sub a.M cO)) a.R)) 1)
      (sqrtE (newton (sqrtN a)) (sqrtN a)), k⟩

/-! ## Checked operations (`ballArith`) -/

/-- Checked sum. -/
def add (a b : B) : B := addR a b (band a.ok b.ok)

/-- Checked negation. -/
def neg (a : B) : B := negR a a.ok

/-- Checked product. -/
def mul (a b : B) : B := mulR a b (band a.ok b.ok)

/-- Checked inverse (`ok` requires `r < |m|`). -/
def inv (a : B) : B := invR a (band a.ok (invV a))

/-- Checked square root (`ok` requires `r < m` and a positive Newton value). -/
def sqrt (a : B) : B := sqrtR a (band a.ok (sqrtV a))

/-- Positivity test: `ok` and `m - r > 0` (i.e. `O + R < M`). -/
def pos (a : B) : Bool := band a.ok (Nat.blt (Nat.add cO a.R) a.M)

/-- Upper bound `|M - 2^128| + R` of `|x| · 2^64` on the ball. -/
def sup (a : B) : Nat := Nat.add (am a) a.R

end B

/-- The ball arithmetic (centre pass of the pair certificate). -/
def ballArith : Arith B where
  ofRat := B.ofRat
  add := B.add
  neg := B.neg
  mul := B.mul
  inv := B.inv
  sqrt := B.sqrt
  sq a := B.mul a a

end QStab.Cert.Pair
