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

/-- The shape-region parameters and scaled allocations in a width payment certificate. -/
structure Prices where
  /-- The width covered by the certificate. -/
  q : ℕ
  /-- The cap on the height index used for this region. -/
  R : ℕ
  /-- The area allowance above the width in the covered region. -/
  area : ℕ
  /-- The extra area allowance above the square contribution in the covered region. -/
  E : ℕ
  /-- The mesh denominator for covering the possible profile sums. -/
  D : ℕ
  /-- The common denominator of reserve and payment weights. -/
  scale : ℕ
  /-- The scaled reserve remaining after the allowed payments. -/
  reserve : ℕ
  /-- The list of strip sizes, coefficient indices and scaled allocations. -/
  pay : List (ℕ × ℕ × ℕ)

namespace Prices

/-- The upper bound on the total site heights for a strip of size i. -/
@[expose] def maxSum (v : Prices) (i : ℕ) : ℕ :=
  i * (v.q-i) + min (i*v.R) (min v.area ((v.R+1)*v.R+v.E))

/-- The residual area allowance at a strip size, including cells beyond the height cap. -/
@[expose] def offSquare (v : Prices) (i : ℕ) : ℕ :=
  (i-(v.R+1)) * (v.q-i) + v.E

/-- The integer cutoff on the top level at one mesh position. -/
@[expose] def topDim (v : Prices) (i j : ℕ) : ℕ :=
  (i * (j - (v.q-i+1)*v.D)) / (v.q*v.D)

end Prices

/-- The two constant heights use a common denominator. -/
structure Levels where
  /-- The numerator of the level used on the initial block of sites. -/
  head : ℕ
  /-- The numerator of the level used on the remaining sites. -/
  tail : ℕ
  /-- The common denominator of both site levels. -/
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

/-- The lower two-level profile at the given mesh position. -/
@[expose] def low (v : Prices) (i j : ℕ) : Levels :=
  smooth v i (i*j) v.D

/-- The upper two-level profile at the next mesh position, capped by the region's sum bound. -/
@[expose] def high (v : Prices) (i j : ℕ) : Levels :=
  smooth v i (min (i*(j+1)) (v.maxSum i * v.D)) v.D

/-- The level numerator for site s when the initial block has p sites. -/
@[expose] def entry (e : Levels) (p s : ℕ) : ℕ :=
  if s < p then e.head else e.tail

/-- The numerator of the sum of the first i sites of the two-level profile. -/
@[expose] def total (e : Levels) (p i : ℕ) : ℕ :=
  min p i * e.head + (i-p)*e.tail

/-- The denominator, positivity and range checks for a two-level profile. -/
@[expose] def basic (e : Levels) (v : Prices) (i : ℕ) : Bool :=
  decide (0 < e.den ∧ 0 < e.tail ∧ e.tail ≤ e.head ∧ e.head ≤ (v.q-i+v.R)*e.den)

/-- Checks that the lower profile fits the beginning of a mesh cell. -/
@[expose] def testLow (e : Levels) (v : Prices) (i j : ℕ) : Bool :=
  let p := v.R+1
  e.basic v i && decide (e.total p i * v.D ≤ i*j*e.den ∧
    (e.head = e.tail ∨ (p < i ∧ (p*e.head + v.offSquare i*e.den)*v.D ≤ i*j*e.den)))

/-- Checks that the upper profile covers the end of a mesh cell. -/
@[expose] def testHigh (e : Levels) (v : Prices) (i j : ℕ) : Bool :=
  let p := v.R+1
  e.basic v i && decide (min (i*(j+1)) (v.maxSum i*v.D) * e.den ≤ e.total p i*v.D ∧
    (e.head = e.tail ∨ (p < i ∧ v.offSquare i*e.den ≤ (i-p)*e.tail)))

end Levels

end LiebAll.Cycles.Width
