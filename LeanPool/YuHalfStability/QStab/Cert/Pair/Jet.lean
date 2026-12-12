/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Ball

/-!
# C-B1 arithmetic core: first-order jets of balls (computational part)

Core Lean only. A jet `⟨v, d0, d1, d2⟩ : J` encloses, on a box `X` with half-widths `h`, a function `g` and its
partial derivatives with respect to the normalised coordinates: `v ∋ g(p)` and `dₖ ∋ hₖ · ∂ₖ g(p)` for every
point `p` of the box (`QStab.Cert.Pair.JEnc` in `JetSound.lean`), provided `J.ok`.

Validity (approved design, lead 2026-10-10): the derivative balls produced by jet operations are always flagged
`true`, and the flag of the value ball `v` carries the validity of the inputs' value flags and of the inverse /
square-root conditions. `JEnc` carries the invariant "derivative flags are `true`" as a non-gated conjunct, so
`J.ok` of a result (which then equals its `v.ok`) implies `J.ok` of all inputs, which is what the chain rule needs.

Rules: `(fg)' = f'g + fg'` (fused `B.dot2`), `(1/f)' = f' · (-(1/f)²)`, `(√f)' = f' · 1/(√f + √f)`.

Kernel-cost notes (see `scratch/cb1a`): the jet arguments are destructured with `J.casesOn`, so the field
expressions of every jet are built from the fields of its inputs (not from tuple projections); identical values
reached through different tuple entries (e.g. the `w`-independent entries of the two `φ`-tuples of Case 1) are
then structurally equal and computed once by the kernel's whnf cache. Products and sums with the exact zero jet
(the zero entries of `QStab.Sec9.Tup.const`) are detected by one cheap test (`B.isZ0` of the value ball first).
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-- A first-order jet: value ball `v` and the balls `d0, d1, d2` of the three scaled partial derivatives. -/
structure J where
  /-- value -/
  v : B
  /-- scaled derivative along coordinate 0 -/
  d0 : B
  /-- scaled derivative along coordinate 1 -/
  d1 : B
  /-- scaled derivative along coordinate 2 -/
  d2 : B

namespace J

/-- Validity of a jet: all four flags (`band` = `&&`, see `J.ok_eq_true`). -/
def ok (a : J) : Bool := band a.v.ok (band a.d0.ok (band a.d1.ok a.d2.ok))

/-- Mean-value bound `Σₖ sup |dₖ|` (fixed point, scale `2^64`). -/
def dsum (a : J) : Nat := Nat.add (Nat.add (B.sup a.d0) (B.sup a.d1)) (B.sup a.d2)

/-- The constant jet of `n / d` (zero derivatives). -/
def ofRat (n : Int) (d : Nat) : J := ⟨B.ofRat n d, B.zero, B.zero, B.zero⟩

/-- The three balls are exact zeros. -/
def isC (a0 a1 a2 : B) : Bool := bsel (B.isZ0 a0) (bsel (B.isZ0 a1) (B.isZ0 a2) false) false

/-- General sum (fields of the two jets). -/
def addG (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  ⟨B.addR av bv (band av.ok bv.ok), B.addR a0 b0 true, B.addR a1 b1 true, B.addR a2 b2 true⟩

/-- `a + 0` (the second jet is the exact zero jet). -/
def addKa (av a0 a1 a2 bv : B) : J :=
  ⟨⟨av.M, av.R, band av.ok bv.ok⟩, ⟨a0.M, a0.R, true⟩, ⟨a1.M, a1.R, true⟩, ⟨a2.M, a2.R, true⟩⟩

/-- `0 + b` (the first jet is the exact zero jet). -/
def addKb (av bv b0 b1 b2 : B) : J :=
  ⟨⟨bv.M, bv.R, band av.ok bv.ok⟩, ⟨b0.M, b0.R, true⟩, ⟨b1.M, b1.R, true⟩, ⟨b2.M, b2.R, true⟩⟩

/-- Sum with the zero-jet shortcuts. -/
def addF (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  bsel (B.isZ0 bv) (bsel (isC b0 b1 b2) (addKa av a0 a1 a2 bv) (addG av a0 a1 a2 bv b0 b1 b2))
    (bsel (B.isZ0 av) (bsel (isC a0 a1 a2) (addKb av bv b0 b1 b2) (addG av a0 a1 a2 bv b0 b1 b2))
      (addG av a0 a1 a2 bv b0 b1 b2))

/-- Sum. -/
def add (a b : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  J.casesOn (motive := fun _ => J) b fun bv b0 b1 b2 => addF av a0 a1 a2 bv b0 b1 b2

/-- Negation. -/
def neg (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  ⟨B.negR av av.ok, B.negR a0 true, B.negR a1 true, B.negR a2 true⟩

/-- General product (Leibniz rule, fused derivative products). -/
def mulG (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  ⟨B.mulR av bv (band av.ok bv.ok), B.dot2 a0 bv av b0 true, B.dot2 a1 bv av b1 true,
    B.dot2 a2 bv av b2 true⟩

/-- Product with the exact zero jet. -/
def mulZ (av bv : B) : J := ⟨⟨B.cO, 0, band av.ok bv.ok⟩, B.zero, B.zero, B.zero⟩

/-- Product with the zero-jet shortcuts. -/
def mulF (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  bsel (B.isZ0 av) (bsel (isC a0 a1 a2) (mulZ av bv) (mulG av a0 a1 a2 bv b0 b1 b2))
    (bsel (B.isZ0 bv) (bsel (isC b0 b1 b2) (mulZ av bv) (mulG av a0 a1 a2 bv b0 b1 b2))
      (mulG av a0 a1 a2 bv b0 b1 b2))

/-- Product. -/
def mul (a b : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  J.casesOn (motive := fun _ => J) b fun bv b0 b1 b2 => mulF av a0 a1 a2 bv b0 b1 b2

/-- Inverse from the fields: value `invR av` (flag `k`), derivatives `aₖ · q` with `q = -(1/f)²`. -/
def invF (av a0 a1 a2 q : B) (k : Bool) : J :=
  ⟨B.invR av k, B.mulR a0 q true, B.mulR a1 q true, B.mulR a2 q true⟩

/-- Inverse: value `1/f`, derivatives `f' · (-(1/f)²)`; valid when `B.invV a.v`. -/
def inv (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  invF av a0 a1 a2 (B.negR (B.mulR (B.invR av true) (B.invR av true) true) true) (band av.ok (B.invV av))

/-- Square root from the fields: value `sqrtR av` (flag `k`), derivatives `aₖ · 1/t` with `t = √f + √f`. -/
def sqrtF (av a0 a1 a2 t : B) (k : Bool) : J :=
  ⟨B.sqrtR av k, B.mulR a0 (B.invR t true) true, B.mulR a1 (B.invR t true) true,
    B.mulR a2 (B.invR t true) true⟩

/-- Square root: value `√f`, derivatives `f' · 1/(√f + √f)`; valid when `B.sqrtV a.v` and the inverse of
`√f + √f` is valid. -/
def sqrt (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  sqrtF av a0 a1 a2 (B.addR (B.sqrtR av true) (B.sqrtR av true) true)
    (band av.ok (band (B.sqrtV av) (B.invV (B.addR (B.sqrtR av true) (B.sqrtR av true) true))))

end J

/-- The jet arithmetic (box pass of the pair certificate). -/
def jetArith : Arith J where
  ofRat := J.ofRat
  add := J.add
  neg := J.neg
  mul := J.mul
  inv := J.inv
  sqrt := J.sqrt
  sq a := J.mul a a

end QStab.Cert.Pair
