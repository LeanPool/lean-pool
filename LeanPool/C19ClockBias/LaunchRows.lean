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
local elab "compactTable " count:num : term => do
  let axis := fun (x : Profile) => mkApp (mkConst ``profileAxis) (toExpr x.toList)
  let rows := (List.range count.getNat).map fun n =>
    let (u, v, f) := coefficients n
    mkApp3 (mkConst ``Col.mk) (axis u) (axis v)
      (mkApp (mkConst ``profilePair) (toExpr f.toList))
  Lean.Meta.mkListLit (mkConst ``Col) rows

@[expose] public section

/-- All launch coefficients in chronological order, generated at elaboration. -/
def launchTable : List Col := compactTable 38

/-- The finite certificate ends at layer 37. The zero extension is never certified. -/
def dataAt (n : ℕ) : Col :=
  launchTable.getD n ⟨fun _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- Validate all consecutive triples against the action-derived identities. -/
theorem checkedSteps : ∀ n : Fin 36,
    certificate n.val (dataAt n) (dataAt (n.val + 1)) (dataAt (n.val + 2)) := by
  decide +kernel

end
end Dent.Transient
