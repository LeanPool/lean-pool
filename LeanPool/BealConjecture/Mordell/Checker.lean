/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Mordell.Tape
public import LeanPool.BealConjecture.Mordell.Congruence

/-!
Certificate checker, from bottom (witness tests) to top
(coefficient enumeration).

Each tester consumes data from a bit tape; success means the final
tape is nonzero. Data read off the tape is entirely untrusted. For
conditions we use arithmetic on naturals with **zero** for true.

Tests are grouped into layers with a boundary for inlining:
`search`, `form`, `sieve`, `solve`, `angle`. Each layer takes a tester
argument for the next layer.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check


/-! ## Arithmetic -/

/-- Coordinates of a vector used by the Mordell certificate checker. -/
structure Vec where
  /-- The `x` input of `Vec`, of type `ℕ`. -/
  x : ℕ
  /-- The `y` input of `Vec`, of type `Z`. -/
  y : Z

/-- The determinant for the Mordell finite exclusion, given by `r.y.scale p.x - p.y.scale r.x`. -/
def Vec.det (p r : Vec) := r.y.scale p.x - p.y.scale r.x

/-- The binary cubic coefficients used by the Mordell checker. -/
structure Form where
  /-- The `a` parameter of `Form`, of type `ℕ`. -/
  a : ℕ
  /-- The `b` parameter of `Form`, of type `ℕ`. -/
  b : ℕ
  /-- The `c` parameter of `Form`, of type `Z`. -/
  c : Z
  /-- The `d` parameter of `Form`, of type `Z`. -/
  d : Z

namespace Form

variable (f : Form)

/-- The parameter for the Mordell finite exclusion, given by `Z.nat (f.b ^ 2) - f.c.scale f.a`. -/
def A := Z.nat (f.b ^ 2) - f.c.scale f.a
/-- The b2 for the Mordell finite exclusion, given by `f.c.scale f.b - f.d.scale f.a`. -/
def B2 := f.c.scale f.b - f.d.scale f.a
/-- The parameter for the Mordell finite exclusion, given by `f.B2.half`. -/
def B := f.B2.half
/-- The c for the Mordell finite exclusion, given by `Z.nat f.c.sq - f.d.scale f.b`. -/
def C := Z.nat f.c.sq - f.d.scale f.b
/-- The disc for the Mordell finite exclusion, given by `Z.nat f.B.sq - f.A * f.C`. -/
def disc := Z.nat f.B.sq - f.A * f.C
/-- The index type for the Mordell finite exclusion, given by `f.disc.abs`. -/
def D := f.disc.abs

/-- Evaluate the cubic represented by the form at the input vector. -/
def F (p : Vec) :=
  Z.nat (f.a * p.x ^ 3)
    + p.y.scale (3 * f.b * p.x ^ 2)
    + (f.c.scale (3 * p.x) + f.d * p.y).scale p.y.sq

/-- The parameter for the Mordell finite exclusion, given by `f.A.scale (p.x ^ 2) + (f.B *
  p.y).scale (2 * p.x) + f.C.scale p.y.sq`. -/
def H (p : Vec) :=
  f.A.scale (p.x ^ 2) + (f.B * p.y).scale (2 * p.x) + f.C.scale p.y.sq

/-- The bilinear pairing for the Mordell finite exclusion, given by `f.A.scale (p.x * q.x) +
  f.B * (p.y.scale q.x + q.y.scale p.x) + f.C * p.y * q.y`. -/
def dot (p q : Vec) :=
  f.A.scale (p.x * q.x) + f.B * (p.y.scale q.x + q.y.scale p.x) + f.C * p.y * q.y

/-- The spread for the Mordell finite exclusion, given by `(f.dot p q * f.dot q r * f.dot r
  p).toNat`. -/
def spread (p q r : Vec) :=
  (f.dot p q * f.dot q r * f.dot r p).toNat

/-- The weight for the Mordell finite exclusion, given by `2 * f.disc.toNat`. -/
def weight := 2 * f.disc.toNat

/-- The score for the Mordell finite exclusion, given by `let h := f.H p (h.scale h.sq + Z.nat
  (f.weight * (f.F p).sq)).toNat`. -/
def score (p : Vec) :=
  let h := f.H p
  (h.scale h.sq + Z.nat (f.weight * (f.F p).sq)).toNat

/-! ## Witnesses -/

/-- The t for the Mordell finite exclusion, given by `f.D ^ m`. -/
def T (m : ℕ) := f.D ^ m

/-- `r` is line information mod 3 (unused when 3 ∤ D). -/
def factor (r p : Vec) (folds : Folds := standardFolds) : ℕ :=
  branch (folds := folds) (f.D % 3) (branch (folds := folds) ((p.det r).abs % 3) 1 3) 3

/-- The good for the Mordell finite exclusion, given by `eq (p.x.gcd p.y.abs) 1 + neg (eq (f.F
  p).abs (f.T m))`. -/
def good (m : ℕ) (p : Vec) :=
  eq (p.x.gcd p.y.abs) 1 + neg (eq (f.F p).abs (f.T m))

/-- The distance for the Mordell finite exclusion, given by `standardFolds) := gap (f.T m) m
  (f.F p).abs (f.H p).abs (f.factor (folds := folds) r p)`. -/
def distance (m : ℕ) (r p : Vec) (folds : Folds := standardFolds) :=
  gap (f.T m) m (f.F p).abs (f.H p).abs (f.factor (folds := folds) r p)

/-- Check a radial witness for the form on the specified interval. -/
def radial (m : ℕ) (r : Vec) (L : ℕ) (p : Vec) (folds : Folds := standardFolds) :=
  f.good m p +
    lt (f.score p * (L ^ 3 + f.weight * f.T m ^ 2))
       ((f.D * f.distance (folds := folds) m r p ^ 2) ^ 3)

/-- Check an angular witness between the given lower and upper bounds. -/
def angular (m : ℕ) (r : Vec) (L U : ℕ) (p : Vec) (folds : Folds := standardFolds) :=
  f.good m p +
    lt (2 * (L ^ 2 * U * (f.F p).sq + f.T m ^ 2 * f.score p))
       ((f.distance (folds := folds) m r p * L) ^ 2 * (f.H p).sq)

end Form

/-! ## Tape of witnesses -/

/-- The vector for the Mordell finite exclusion, given by `field 6 fun b => field (b + 1) fun x
  => field (b + 1) fun y => k ⟨x, ⟨y, 2 ^ b⟩⟩`. -/
def vector (k : Vec → Test) : Test :=
  field 6 fun b =>
    field (b + 1) fun x =>
      field (b + 1) fun y =>
        k ⟨x, ⟨y, 2 ^ b⟩⟩

/-- The bound for the Mordell finite exclusion, given by `field 7 fun n => k (2 ^ n)`. -/
def bound (k : ℕ → Test) : Test :=
  field 7 fun n => k (2 ^ n)

/-- Certify `L < H(t)` implies `U < H(t)`. -/
def angle (f : Form) (m : ℕ) (r : Vec) (L U : ℕ) (folds : Folds := standardFolds) : Test :=
  vector fun p =>
    need (folds := folds) (f.angular (folds := folds) m r L U p) <|
      ifNeeded (folds := folds) f.disc.negative <|
        vector fun q => vector fun s =>
          need (folds := folds) (f.angular (folds := folds) m r L U q + f.angular (folds :=
            folds) m r L U s + f.spread p q s) done

/-- Starting with `L < H(t)`, until `L ≥ 2^64`, move to a new bound. -/
def bands (test : ℕ → ℕ → Test) (fuel : ℕ) (L : ℕ) (folds : Folds := standardFolds) : Test :=
  folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest L =>
      ifNeeded (folds := folds) (lt L (2 ^ 64)) <|
        bound fun U => both (folds := folds) (test L U) (rest U))
    fuel L

/-- Run the witness test for candidate exponents and residue lines. -/
def solve (test : Form → ℕ → Vec → ℕ → ℕ → Test)
    (f : Form) (m : ℕ) (r : Vec) (folds : Folds := standardFolds) : Test :=
  bound fun L => vector fun p =>
    need (folds := folds) (f.radial (folds := folds) m r L p) (bands (folds :=
      folds) (test f m r) 16 L)

/-! ## Mod 3 sieve (folds := folds) -/

/-- Visit four directions, with F and H at the direction. -/
def Form.four {α : Type} (f : Form) (join : α → α → α)
    (visit : Vec → Z → Z → α) : α :=
  let m := Z.nat f.a + f.c.scale 3
  let n := Z.nat (3 * f.b) + f.d
  let s := f.A + f.C
  let t := f.B.scale 2
  join (visit ⟨1, 0⟩ (Z.nat f.a) f.A) <|
  join (visit ⟨0, 1⟩ f.d f.C) <|
  join (visit ⟨1, 1⟩ (m + n) (s + t))
       (visit ⟨1, -1⟩ (m - n) (s - t))

/-- The match 9 for the Mordell finite exclusion, given by `eq (F.abs % 9) (T % 9) * eq (F.abs
  % 9 + T % 9) 9`. -/
def match9 (T : ℕ) (F : Z) :=
  eq (F.abs % 9) (T % 9) * eq (F.abs % 9 + T % 9) 9

/-- If 3∤D, just check once if any of the four lines survives.
If 3∣D, check each surviving line separately. -/
def sieve (test : Form → ℕ → Vec → Test) (f : Form) (m : ℕ) (folds : Folds :=
  standardFolds) : Test :=
  branch (folds := folds) (f.D % 3)
    (f.four (both (folds := folds)) (fun r F H =>
      ifNeeded (folds := folds) (match9 (f.T m) F + neg (H.abs % 3)) (test f m r)))
    (ifNeeded (folds := folds) (f.four (· * ·) (fun _ F _ => match9 (f.T m) F)) (test f m ⟨0, 0⟩))

/-! ## Per form (folds := folds) -/

/-- Test the starting exponent (even if already too large), then
keep incrementing as long as the size condition holds. -/
def exponents (D : ℕ) (test : ℕ → Test) (fuel : ℕ) (m : ℕ)
    (folds : Folds := standardFolds) : Test :=
  folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest m =>
      branch (folds := folds) (le (D ^ (2 * (m + 1) + 1)) (2 ^ 167))
        (both (folds := folds) (test m) (rest (m + 1)))
        (test m))
    fuel m

/-- The preliminary arithmetic conditions a candidate form must satisfy. -/
def Form.necessary (f : Form) :=
  le 2 f.D + le (3 * f.A.sq) (4 * f.D) + le (27 * f.a ^ 4) (256 * f.D) +
  eq ((f.A.abs.gcd f.B.abs).gcd f.C.abs) 1

/-- Apply the certificate test for the form after the preliminary checks. -/
def form (test : Form → ℕ → Test) (f : Form) (folds : Folds := standardFolds) : Test :=
  ifNeeded (folds := folds) f.B2.even <|
    ifNeeded (folds := folds) f.necessary (exponents (folds := folds) f.D (test f) 100 5)

/-! ## Enumerating coefficients

Digit functions etc mirror `Key.lean`.
-/

/-- The endpoint for the Mordell finite exclusion, given by `field 20 fun n => k ⟨n, 524288⟩`. -/
def endpoint (k : Z → Test) : Test :=
  field 20 fun n => k ⟨n, 524288⟩

/-- Read strict endpoints for the current coefficient and validate them
via its key digit. Loop over the necessary interval; send down the key
bounds adjusted for this digit. -/
def digitLoop (lo hi : Z) (w : ℕ) (limit : ℕ) (digit : Z → Z)
    (body : Z → Z → Z → Test) (folds : Folds := standardFolds) : Test :=
  endpoint fun left => endpoint fun right =>
    let l := digit left
    let r := digit right
    need (folds := folds) (l.negative * (l.scale w + Z.nat w).le lo +
          (Z.nat limit).le r * hi.le (r.scale w)) <|
      loop (folds := folds) (fun i =>
        let x := right - Z.nat (i + 1)
        let v := (digit x).scale w
        body x (lo - v) (hi - v))
      (right - left - 1).toNat

/-- The limit b for the Mordell finite exclusion, given by `standardFolds) := branch (folds :=
  folds) a 14 a`. -/
def limitB (a : ℕ) (folds : Folds := standardFolds) := branch (folds := folds) a 14 a
/-- The digit b for the Mordell finite exclusion, given by `standardFolds) := branch (folds :=
  folds) a (b - 1) b`. -/
def digitB (a : ℕ) (b : Z) (folds : Folds := standardFolds) := branch (folds := folds) a (b - 1) b

/-- The limit c for the Mordell finite exclusion, given by `standardFolds) := branch (folds :=
  folds) a (2 * b) 445`. -/
def limitC (a b : ℕ) (folds : Folds := standardFolds) := branch (folds := folds) a (2 * b) 445
/-- The digit c for the Mordell finite exclusion, given by `standardFolds) := branch (folds :=
  folds) a c (Z.nat 222 - (Z.nat (b ^ 2) - c.scale a))`. -/
def digitC (a b : ℕ) (c : Z) (folds : Folds := standardFolds) :=
  branch (folds := folds) a c (Z.nat 222 - (Z.nat (b ^ 2) - c.scale a))

/-- The offset for the Mordell finite exclusion, given by `standardFolds) := branch (folds :=
  folds) a (148676 - (148676 - 816 * b ^ 2)) 148676`. -/
def offset (a b : ℕ) (folds : Folds := standardFolds) :=
  branch (folds := folds) a (148676 - (148676 - 816 * b ^ 2)) 148676

/-- The limit d for the Mordell finite exclusion, given by `standardFolds) := 2 * offset (folds
  := folds) a b + 1`. -/
def limitD (a b : ℕ) (folds : Folds := standardFolds) := 2 * offset (folds := folds) a b + 1

/-- The signed digit for the last coordinate in the Mordell enumeration. -/
def digitD (a b : ℕ) (c d : Z) (folds : Folds := standardFolds) : Z :=
  let f : Form := ⟨a, b, c, d⟩
  let slope := f.A.scale (2 * b) - f.B2.scale a
  let raw := Z.nat f.B2.sq - f.A.scale 4 * f.C
  Z.nat (branch (folds := folds) slope.negative 0 (Z.nat (offset (folds := folds) a b + 1)
    + raw).toNat) - 1

/-- Check the forms in an interval of the enumeration. -/
def search (test : Form → Test) (l r : ℕ) (folds : Folds := standardFolds) : Test :=
  digitLoop (folds := folds) (Z.nat l) (Z.nat r) 3750000000 25 id fun a lo hi =>
    let a := a.toNat
    digitLoop (folds := folds) lo hi 150000000 (limitB (folds := folds) a) (digitB (folds :=
      folds) a) fun b lo hi =>
      let b := b.toNat
      digitLoop (folds := folds) lo hi 300000 (limitC (folds := folds) a b) (digitC (folds :=
        folds) a b) fun c lo hi =>
        digitLoop (folds := folds) lo hi 1 (limitD (folds := folds) a b) (digitD (folds :=
          folds) a b c) fun d _ _ =>
          test ⟨a, b, c, d⟩

/-- Check one key interval [l,r). -/
def checker (l r : ℕ) (folds : Folds := standardFolds) : Test :=
  search (folds := folds)
    (form (folds := folds) (sieve (folds := folds)
      (solve (folds := folds) (angle (folds := folds))))) l r

end OAI.NumberTheory.Beal.Mordell.Check
