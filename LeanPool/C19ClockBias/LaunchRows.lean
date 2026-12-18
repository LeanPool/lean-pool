/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.QuadraticLift
meta import Lean.Elab.Term

/-! # An exact polynomial certificate for a compact launch

We choose the material profiles at layers 35 and 36, scaled by 361^35,
then solve the reversible linear recurrence backwards for the two initial
profiles. The two initial axial corrections vanish. No later layer is
imposed on the dynamics.

The local elaborator supplies only integer data. The kernel checks the material
identities without division and the full axial recurrence via `certificate`
at each step. `CompactHistory` lifts those identities to the free evolution.
-/

namespace Dent.Transient

/-- Read an integer profile indexed by the five folded axis classes. -/
@[expose] public def profileAxis (x : List ℤ) : Axis := fun i => x.getD i.val 0

/-- Read a row-major table on pairs of folded classes. -/
@[expose] public def profilePair (x : List ℤ) : Pair := fun i j => x.getD (5 * i.val + j.val) 0

meta section
open Lean Elab Term

/-- Integer coordinates used only during elaboration. -/
abbrev Profile := Array Int

/-- Reflection at the lower end of the folded grid. -/
def leftIndex : Array Nat := #[1, 0, 1, 2, 3]

/-- Reflection at the upper end of the folded grid. -/
def rightIndex : Array Nat := #[1, 2, 3, 4, 3]

/-- Solve the material recurrence for either outer layer given the other two. -/
def materialStep (x y : Profile) : Profile :=
  (Array.range 5).map fun j =>
    y[j]! - x[j]! - 12 * (2 * y[j]! - y[leftIndex[j]!]! - y[rightIndex[j]!]!) / 361

/-- Recover the initial profiles from the specified pair at layers 35 and 36. -/
def launchSeeds (x y : Profile) : Profile × Profile := Id.run do
  let mut a := x.map (· * 361 ^ 35)
  let mut b := y.map (· * 361 ^ 35)
  for _ in [:35] do
    let z := materialStep b a
    b := a
    a := z
  return (a, b)

/-- Pair contribution of one material quadrature to the axial source. -/
def pairStep (u v : Profile) (j k : Nat) : Int :=
  u[j]! * v[j]! + u[k]! * v[k]! + 2 * (u[j]! * v[k]! + u[k]! * v[j]!)

/-- Apply the folded spatial operator to the current pair profile. -/
def pairDifference (q : Profile) (i j : Nat) : Int :=
  let f := fun a b => q[5 * a + b]!
  let l := leftIndex[i]!
  let r := rightIndex[i]!
  let s := leftIndex[j]!
  let t := rightIndex[j]!
  20 * f i j - 4 * (f l j + f r j + f i s + f i t) -
    (f l s + f l t + f r s + f r t)

/-- Generate a candidate row using both material quadratures and both axial layers. -/
def coefficients (n : Nat) : Profile × Profile × Profile := Id.run do
  let (ua, ub) := launchSeeds #[0, 0, 0, 4, -4] #[0, 0, 0, 2, -6]
  let (va, vb) := launchSeeds #[0, 0, 0, 0, 0] #[0, 0, 0, 1, 0]
  let zeroPair := Array.replicate 25 (0 : Int)
  if n == 0 then return (ua, va, zeroPair)
  let mut a := ua
  let mut b := ub
  let mut c := va
  let mut d := vb
  let mut p := zeroPair
  let mut q := zeroPair
  for m in [:n - 1] do
    let u := materialStep a b
    let v := materialStep c d
    let du : Profile := (Array.range 5).map fun j => 2 * b[j]! - a[j]! - u[j]!
    let dv : Profile := (Array.range 5).map fun j => 2 * d[j]! - c[j]! - v[j]!
    let nextPair := (Array.range 25).map fun h =>
      let i := h / 5
      let j := h % 5
      722 * q[h]! - 361 ^ 2 * p[h]! - 2 * pairDifference q i j +
        361 ^ (m + 2) * (pairStep b du i j + pairStep d dv i j)
    a := b
    b := u
    c := d
    d := v
    p := q
    q := nextPair
  return (b, d, q)

end

open Lean Elab Term in
local elab "compactRow " n:num : term => do
  let (u, v, f) := coefficients n.getNat
  let axis := fun (x : Profile) => mkApp (mkConst ``profileAxis) (toExpr x.toList)
  return mkApp3 (mkConst ``Col.mk) (axis u) (axis v)
    (mkApp (mkConst ``profilePair) (toExpr f.toList))

@[expose] public section

/-- Polynomial data at layer 0. -/
def w0 : Col := compactRow 0

/-- Polynomial data at layer 1. -/
def w1 : Col := compactRow 1

/-- Polynomial data at layer 2. -/
def w2 : Col := compactRow 2
theorem row2 : certificate 0 w0 w1 w2 := by decide +kernel

/-- Polynomial data at layer 3. -/
def w3 : Col := compactRow 3
theorem row3 : certificate 1 w1 w2 w3 := by decide +kernel

/-- Polynomial data at layer 4. -/
def w4 : Col := compactRow 4
theorem row4 : certificate 2 w2 w3 w4 := by decide +kernel

/-- Polynomial data at layer 5. -/
def w5 : Col := compactRow 5
theorem row5 : certificate 3 w3 w4 w5 := by decide +kernel

/-- Polynomial data at layer 6. -/
def w6 : Col := compactRow 6
theorem row6 : certificate 4 w4 w5 w6 := by decide +kernel

/-- Polynomial data at layer 7. -/
def w7 : Col := compactRow 7
theorem row7 : certificate 5 w5 w6 w7 := by decide +kernel

/-- Polynomial data at layer 8. -/
def w8 : Col := compactRow 8
theorem row8 : certificate 6 w6 w7 w8 := by decide +kernel

/-- Polynomial data at layer 9. -/
def w9 : Col := compactRow 9
theorem row9 : certificate 7 w7 w8 w9 := by decide +kernel

/-- Polynomial data at layer 10. -/
def w10 : Col := compactRow 10
theorem row10 : certificate 8 w8 w9 w10 := by decide +kernel

/-- Polynomial data at layer 11. -/
def w11 : Col := compactRow 11
theorem row11 : certificate 9 w9 w10 w11 := by decide +kernel

/-- Polynomial data at layer 12. -/
def w12 : Col := compactRow 12
theorem row12 : certificate 10 w10 w11 w12 := by decide +kernel

/-- Polynomial data at layer 13. -/
def w13 : Col := compactRow 13
theorem row13 : certificate 11 w11 w12 w13 := by decide +kernel

/-- Polynomial data at layer 14. -/
def w14 : Col := compactRow 14
theorem row14 : certificate 12 w12 w13 w14 := by decide +kernel

/-- Polynomial data at layer 15. -/
def w15 : Col := compactRow 15
theorem row15 : certificate 13 w13 w14 w15 := by decide +kernel

/-- Polynomial data at layer 16. -/
def w16 : Col := compactRow 16
theorem row16 : certificate 14 w14 w15 w16 := by decide +kernel

/-- Polynomial data at layer 17. -/
def w17 : Col := compactRow 17
theorem row17 : certificate 15 w15 w16 w17 := by decide +kernel

/-- Polynomial data at layer 18. -/
def w18 : Col := compactRow 18
theorem row18 : certificate 16 w16 w17 w18 := by decide +kernel

/-- Polynomial data at layer 19. -/
def w19 : Col := compactRow 19
theorem row19 : certificate 17 w17 w18 w19 := by decide +kernel

/-- Polynomial data at layer 20. -/
def w20 : Col := compactRow 20
theorem row20 : certificate 18 w18 w19 w20 := by decide +kernel

/-- Polynomial data at layer 21. -/
def w21 : Col := compactRow 21
theorem row21 : certificate 19 w19 w20 w21 := by decide +kernel

/-- Polynomial data at layer 22. -/
def w22 : Col := compactRow 22
theorem row22 : certificate 20 w20 w21 w22 := by decide +kernel

/-- Polynomial data at layer 23. -/
def w23 : Col := compactRow 23
theorem row23 : certificate 21 w21 w22 w23 := by decide +kernel

/-- Polynomial data at layer 24. -/
def w24 : Col := compactRow 24
theorem row24 : certificate 22 w22 w23 w24 := by decide +kernel

/-- Polynomial data at layer 25. -/
def w25 : Col := compactRow 25
theorem row25 : certificate 23 w23 w24 w25 := by decide +kernel

/-- Polynomial data at layer 26. -/
def w26 : Col := compactRow 26
theorem row26 : certificate 24 w24 w25 w26 := by decide +kernel

/-- Polynomial data at layer 27. -/
def w27 : Col := compactRow 27
theorem row27 : certificate 25 w25 w26 w27 := by decide +kernel

/-- Polynomial data at layer 28. -/
def w28 : Col := compactRow 28
theorem row28 : certificate 26 w26 w27 w28 := by decide +kernel

/-- Polynomial data at layer 29. -/
def w29 : Col := compactRow 29
theorem row29 : certificate 27 w27 w28 w29 := by decide +kernel

/-- Polynomial data at layer 30. -/
def w30 : Col := compactRow 30
theorem row30 : certificate 28 w28 w29 w30 := by decide +kernel

/-- Polynomial data at layer 31. -/
def w31 : Col := compactRow 31
theorem row31 : certificate 29 w29 w30 w31 := by decide +kernel

/-- Polynomial data at layer 32. -/
def w32 : Col := compactRow 32
theorem row32 : certificate 30 w30 w31 w32 := by decide +kernel

/-- Polynomial data at layer 33. -/
def w33 : Col := compactRow 33
theorem row33 : certificate 31 w31 w32 w33 := by decide +kernel

/-- Polynomial data at layer 34. -/
def w34 : Col := compactRow 34
theorem row34 : certificate 32 w32 w33 w34 := by decide +kernel

/-- Polynomial data at layer 35. -/
def w35 : Col := compactRow 35
theorem row35 : certificate 33 w33 w34 w35 := by decide +kernel

/-- Polynomial data at layer 36. -/
def w36 : Col := compactRow 36
theorem row36 : certificate 34 w34 w35 w36 := by decide +kernel

/-- Polynomial data at layer 37. -/
def w37 : Col := compactRow 37
theorem row37 : certificate 35 w35 w36 w37 := by decide +kernel
end
end Dent.Transient
