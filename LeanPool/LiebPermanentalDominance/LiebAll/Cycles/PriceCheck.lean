/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PriceData

/-! # Exact arithmetic for the shared Newton terms

At each even size the reserve is tested first, starting at mean one.
Once it suffices, all larger means are covered. At lower means test the
sum of the reserve and the allocated terms, rounding each contribution
down at a common scale.
-/

public section

namespace LiebAll.Cycles.Width

open Rank

/-- The factorial-quotient binomial coefficient used in the integer evaluation. -/
@[expose] def comb (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- The natural-number evaluation of the iterated unit-step forward difference. -/
@[expose] def difference (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => difference f k (a+1) - difference f k a

/-- The integer numerator of a shifted product evaluated at a fixed grid point. -/
@[expose] def evaluation (e : Levels) (p i a : ℕ) :=
  block (fun j => (i-1-j+a)*e.den + e.entry p j) i

/-- The numerator of a reflected site height in the selected profile. -/
@[expose] def rawSite (v : Prices) (e : Levels) (i j : ℕ) :=
  (v.q+(v.q-i)+j)*e.den - e.entry (v.R+1) j

/-- The direct integer product formula for the numerator and denominator of the width cost. -/
@[expose] def rawSlow (v : Prices) (i : ℕ) (e : Levels) : ℕ × ℕ :=
  (down v.q i * block (fun j => rawSite v e i j + (v.R+v.q)*e.den) i,
    up v.R i * block (rawSite v e i) i)

/-- Whether the two levels agree and have an integer value. -/
@[expose] def integral (e : Levels) : Bool :=
  decide (e.head = e.tail ∧ e.den ∣ e.head)

/-- Computes the width cost, using the factorial formula for constant integer profiles. -/
@[expose] def raw (v : Prices) (i : ℕ) (e : Levels) : ℕ × ℕ :=
  if integral e then
    let h := e.head/e.den
    (down v.q i * down (v.R+3*v.q-1-h) i, up v.R i * down (2*v.q-1-h) i)
  else rawSlow v i e

/-- The rational reflected forward difference, evaluated in factorial form when the levels are
integral. -/
@[expose] def reflectedCost (e : Levels) (p i k : ℕ) : ℕ × ℕ :=
  if integral e then (i.factorial * comb (i-1+e.head/e.den) (i-k), k.factorial)
  else (difference (evaluation e p i) k 0, k.factorial * e.den^i)

/-- The integer numerator and denominator of the gain at a specified strip size and coefficient
index. -/
@[expose] def gain (v : Prices) (i k : ℕ) (e : Levels) : ℕ × ℕ :=
  let q := v.q
  let t := q-i
  let coeff := reflectedCost e (v.R+1) i k
  (i.factorial * comb i k ^ 2 * (2*q-1) * comb (2*q+t-1) i * coeff.2,
    (2*q-1-i) * comb (2*q-1) i * (up v.R k * coeff.1 * comb (q-k) t))

/-- The common fixed-point denominator used to compare width payments. -/
@[expose] def units : ℕ := 10^40

/-- The downward-rounded allowance contributed by a weighted rational gain. -/
@[expose] def charge (v : Prices) (w : ℕ) (f : ℕ × ℕ) : ℕ :=
  units * w * f.1 / (v.scale * f.2)

/-- The sum of charges allocated to the supplied strip size. -/
@[expose] def extra (v : Prices) (i : ℕ) (e : Levels) (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  (l.map fun z => if z.1 = i then charge v z.2.2 (gain v i z.2.1 e) else 0).sum

/-- Searches a bounded sequence of profile bins for one that passes the width comparison at each
step. -/
@[expose] def bins (v : Prices) (i : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | j, m+1 =>
    if v.maxSum i * v.D < i*j then true
    else
      let u := Levels.low v i j
      let a := charge v v.reserve (raw v i u)
      u.testLow v i j &&
        (decide (units ≤ a) ||
          let w := Levels.high v i j
          w.testHigh v i j && decide (units ≤ a + extra v i w v.pay) &&
            bins v i (j+1) m)

/-- Checks all the relevant profile bins for a proposed strip size. -/
@[expose] def widthCheck (v : Prices) (i : ℕ) : Bool :=
  if i ≤ v.R+1+v.E then bins v i v.D (v.D*(v.q+v.R)+1) else true

/-- The total payment allocated to one coefficient index. -/
@[expose] def funds (v : Prices) (k : ℕ) : ℕ :=
  (v.pay.map fun z => if z.2.1 = k then z.2.2 else 0).sum

/-- Checks the price parameters and that every coefficient's payment stays within its budget. -/
@[expose] def budgetCheck (v : Prices) : Bool :=
  decide (0 < v.R ∧ v.R < v.q ∧ 0 < v.D ∧ 0 < v.scale ∧ v.reserve ≤ v.scale) &&
  v.pay.all (fun z => decide (1 ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 ≤ v.q)) &&
  (List.range v.q).all (fun k => decide (v.reserve + funds v k ≤ v.scale))

/-- Checks the payment budget and the width comparison for the even strip sizes. -/
@[expose] def priceCheck (v : Prices) : Bool :=
  budgetCheck v && (List.range (v.q/2)).all (fun i => widthCheck v (2*(i+1)))

end LiebAll.Cycles.Width
