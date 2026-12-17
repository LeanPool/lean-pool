/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WidthCertificate

/-! # Parameters of a price certificate

All fractions of Newton terms have denominator `scale`. Each payment
is a triple of target size, Newton degree and numerator.
-/

public section

namespace LiebAll.Cycles.Width

structure Prices where
  q : ℕ
  R : ℕ
  area : ℕ
  E : ℕ
  D : ℕ
  scale : ℕ
  reserve : ℕ
  pay : List (ℕ × ℕ × ℕ)

namespace Prices

@[expose] def maxSum (v : Prices) (i : ℕ) : ℕ :=
  i * (v.q-i) + min (i*v.R) (min v.area ((v.R+1)*v.R+v.E))

@[expose] def offSquare (v : Prices) (i : ℕ) : ℕ :=
  (i-(v.R+1)) * (v.q-i) + v.E

@[expose] def topDim (v : Prices) (i j : ℕ) : ℕ :=
  (i * (j - (v.q-i+1)*v.D)) / (v.q*v.D)

end Prices

/-- The two constant heights use a common denominator. -/
structure Levels where
  head : ℕ
  tail : ℕ
  den : ℕ

namespace Levels

/-- Smooth the heights to their common mean unless doing so exceeds
the number of cells allowed outside the square. -/
@[expose] def smooth (v : Prices) (i a b : ℕ) : Levels :=
  let p := v.R+1
  let k := i-p
  let w := v.offSquare i
  if k*a ≤ w*b*i then ⟨a,a,b*i⟩
  else ⟨(a-w*b)*k, w*b*p, b*p*k⟩

@[expose] def low (v : Prices) (i j : ℕ) : Levels :=
  smooth v i (i*j) v.D

@[expose] def high (v : Prices) (i j : ℕ) : Levels :=
  smooth v i (min (i*(j+1)) (v.maxSum i * v.D)) v.D

@[expose] def entry (e : Levels) (p s : ℕ) : ℕ :=
  if s < p then e.head else e.tail

@[expose] def total (e : Levels) (p i : ℕ) : ℕ :=
  min p i * e.head + (i-p)*e.tail

@[expose] def basic (e : Levels) (v : Prices) (i : ℕ) : Bool :=
  decide (0 < e.den ∧ 0 < e.tail ∧ e.tail ≤ e.head ∧ e.head ≤ (v.q-i+v.R)*e.den)

@[expose] def testLow (e : Levels) (v : Prices) (i j : ℕ) : Bool :=
  let p := v.R+1
  e.basic v i && decide (e.total p i * v.D ≤ i*j*e.den ∧
    (e.head = e.tail ∨ (p < i ∧ (p*e.head + v.offSquare i*e.den)*v.D ≤ i*j*e.den)))

@[expose] def testHigh (e : Levels) (v : Prices) (i j : ℕ) : Bool :=
  let p := v.R+1
  e.basic v i && decide (min (i*(j+1)) (v.maxSum i*v.D) * e.den ≤ e.total p i*v.D ∧
    (e.head = e.tail ∨ (p < i ∧ v.offSquare i*e.den ≤ (i-p)*e.tail)))

end Levels

end LiebAll.Cycles.Width
