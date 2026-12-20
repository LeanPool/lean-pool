/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-!
# Finite integer checks for shifted cores

Here `s` is the shift, `r` the core threshold, `c` the exterior size and
`t = r - s + c`. The side sizes are `t + α` and `t + β` with `α ≤ β` and `α + β = r + s`.
The internal edge counts `a, b` and missing cross edge count `m` sum to `e`,
and `k = min a b`. The two error degree bounds are `X = β + d`, `Y = α + d`
where `d = (α * β - e) / (r + s - 1)` uses integer division.

The checks are Boolean functions. Their connection to the inequalities
on the shadow and the degree dispersion is proved separately.
-/

@[expose] public section

namespace FonDerFlaassV2.ShiftedFinite

/-- The uncorrected cubic lower bound for the shifted directed penalty. -/
def base (r : ℤ) : ℤ := r * (r - 1) * (2 * r - 1) / 3

/-- The minimum of the three local corrections for a side of size `x` and error count `f`. -/
def phi (x f : ℤ) : ℤ := min (f * (f + 1)) (min (2 * x * f) (x * f + f * f / x))

/-- Check consecutive integers without building an intermediate list. -/
def allCount (lo : ℤ) (test : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => test (lo + n) && allCount lo test n

/-- Check a Boolean predicate on the closed integer interval from `lo` to `hi`. -/
def allFrom (lo hi : ℤ) (test : ℤ → Bool) : Bool :=
  allCount lo test (hi + 1 - lo).toNat

/-- The independent-side deletion inequalities, with `u` the difference
between the error graph contribution and the dispersion. -/
def deletion : ℕ → ℤ → ℤ → ℤ → ℤ → Prop
  | 0, r, e, x, u => u ≤ phi x e - max 0 (base r - 2 * (r - 1) * e)
  | j + 1, r, e, x, u =>
    u ≤ phi x e - max 0 (base r - 2 * (r - 1) * e) ∧
    (2 < r → 0 < e → ∃ q v : ℤ, 1 ≤ q ∧ q ≤ min x e ∧
      u ≤ phi q e - max 0 (base r - 2 * (r - 1) * e) ∧
      u ≤ q * (q - 1) + 2 * e + v ∧ deletion j (r - 1) (e - q) q v)

/-- Test whether the deletion inequalities force `u < w`. -/
def delOK : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, r, e, x, w => decide (phi x e - max 0 (base r - 2 * (r - 1) * e) < w)
  | j + 1, r, e, x, w =>
    let L := max 0 (base r - 2 * (r - 1) * e)
    decide (phi x e - L < w) ||
      (decide (2 < r ∧ 0 < e) && allFrom 1 (min x e) fun q =>
        decide (phi q e - L < w) || delOK j (r - 1) (e - q) q (w - q * (q - 1) - 2 * e))

/-- Integer tangent to the sum of the degree penalties. The argument
`δ2` bounds twice the total degree deficit from below. -/
def tangent (n δ2 : ℤ) : ℤ :=
  let l := max 0 (δ2 / (2 * n))
  l * (δ2 - n * (l + 1))

/-- Check the final comparison of the shifted shadow upper bound with the directed lower bound.
-/
def endPoint (s r α β c t e m X Y a b cap z d0 L : ℤ) : Bool :=
  let PA := phi X a
  let PB := phi Y b
  let U := min (cap - 2 * t * m) (min (z + PA + PB + 2 * (X + Y - 1 - t) * m) (z - 2 * t * m
    + phi X e))
  let D := max L (d0 - min ((t + β - 2) * a + PA) ((t + α - 2) * b + PB) + 2 * c * min a b)
  decide (U < D + 2 ∨ (s = 2 ∧ r = 5 ∧ α = 3 ∧ a = 5 ∧ b = 1 ∧ m = 0 ∧ c ≤ 2) ∨
      (s = 2 ∧ r = 8 ∧ α = 5 ∧ a = 6 ∧ b = 6 ∧ m = 0 ∧ c = 0))

/-- Check all remaining exterior error counts for a fixed core error parameter `k`. -/
def checkK (s r α β c t e k X Y cap z d0 δ2 n : ℤ) : Bool :=
  let blo := d0 - (3 * r - s - 2) * k
  let dlo := max blo (2 * c * k + tangent n δ2)
  let mhi := min (e - 2 * k) ((cap - 2 - dlo) / (2 * t))
  allFrom 0 mhi fun m =>
    let L := max blo (2 * c * k + tangent n (δ2 + 4 * m))
    decide (cap - 2 * t * m < L + 2) ||
      (endPoint s r α β c t e m X Y k (e - k - m) cap z d0 L &&
       endPoint s r α β c t e m X Y (e - k - m) k cap z d0 L)

/-- Check the permitted core error parameters for one exterior size `c`. -/
def checkC (s r α β c e k0 cap z d0 δ cap2 X Y : ℤ) : Bool :=
  let n := 3 * r - s + 3 * c
  let δ2 := 2 * δ + c * (2 * s + 1 - c)
  let budget := cap2 - 2 - tangent n δ2
  if budget < 2 * c * k0 then true else
    let kmax := if c = 0 then e / 2 else min (e / 2) (budget / (2 * c))
    allFrom k0 kmax fun k => checkK s r α β c (r - s + c) e k X Y cap z d0 δ2 n

/-- Bound a concave quadratic in the exterior size at both endpoints. -/
def uniformLower (s r δ k0 cmax : ℤ) : ℤ :=
  let l := max 0 (δ / (3 * r - s))
  l * (2 * δ - (3 * r - s) * (l + 1)) + min 0 (cmax * (2 * k0 + l * (2 * s - 2 - 3 * l - cmax)))

/-- Check the shifted finite-core comparison for fixed part excesses and error count. -/
def checkE (s r α β e : ℤ) : Bool :=
  let G := (r - s) * α * β + s * (s - 1)
  let cap := G - (r - s) * e
  let z := G - 2 * r * e
  let d0 := base r - 2 * (r - 1) * e
  let K := 3 * r - s - 2
  let k0 := max 1 ((d0 - cap + 2 + K - 1) / K)
  let d := (α * β - e) / (r + s - 1)
  let X := β + d
  (decide (cap < max 0 d0 + 2) || delOK 7 r e X (2 - z)) &&
    if e < 2 * k0 then true else
      let cap2 := min cap (z + phi X e)
      let cmax := (cap2 - 2) / (2 * k0)
      let δ := r * (3 * r - s) - (r - s + α) * (r - s + β) - e
      if cap2 < uniformLower s r δ k0 cmax + 2 then true else
        let cmin := if s = 2 ∧ α = 1 then (1 : ℤ) else 0
        allFrom cmin cmax fun c => checkC s r α β c e k0 cap z d0 δ cap2 X (α + d)

/-- Check the shifted finite-core comparison across the part splits and errors at scale `r`. -/
def checkR (s r : ℤ) : Bool :=
  allFrom 1 ((r + s) / 2) fun α =>
    let β := r + s - α
    let den := 5 * r + s - 6
    let emin := max 0 ((2 * (base r - ((r - s) * α * β + s * (s - 1)) + 2) + den - 1) / den)
    allFrom emin (α * β - 1) fun e => checkE s r α β e

end FonDerFlaassV2.ShiftedFinite
