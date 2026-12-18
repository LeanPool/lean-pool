/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.FiniteRegion
public import LeanPool.C19FieldSectors.Stage2.Stencil

/-! # Axis and pair polynomials on a folded C19 patch -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

/-- Representatives for reflection in the period-eight cell. -/
abbrev K := Fin 5
/-- Reflect an integer coordinate into the range from zero to four. -/
def fold8 (x : ℤ) : K :=
  if x%8=0 then 0 else if x%8=1 ∨ x%8=7 then 1 else
  if x%8=2 ∨ x%8=6 then 2 else if x%8=3 ∨ x%8=5 then 3 else 4

/-- Lower adjacent index, reflected at zero. -/
def lo : K → K := ![1, 0, 1, 2, 3]
/-- Upper adjacent index, reflected at four. -/
def up : K → K := ![1, 2, 3, 4, 3]

theorem folded (x : ℤ) :
    let j := fold8 x
    (fold8 (x-1) = lo j ∧ fold8 (x+1) = up j) ∨
    (fold8 (x-1) = up j ∧ fold8 (x+1) = lo j) := by
  have cases : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases cases with e|e|e|e|e|e|e|e <;>
    simp [fold8, Int.add_emod, Int.sub_emod, e, lo, up]

/-- Fold one Cartesian coordinate of a lattice site. -/
def idx (i : Site) (a : Fin 3) := fold8 (i a)
/-- One-dimensional integer coefficient table. -/
abbrev Axis := K → ℤ
/-- Two-dimensional integer coefficient table. -/
abbrev Pair := K → K → ℤ
/-- Sum of the three one-coordinate profiles. -/
def line (f : Axis) (i : Site) := f (idx i 0) + f (idx i 1) + f (idx i 2)
/-- Sum of the three two-coordinate profiles. -/
def pairs (f : Pair) (i : Site) :=
  f (idx i 0) (idx i 1) + f (idx i 1) (idx i 2) + f (idx i 2) (idx i 0)
/-- C19 difference operator on a single coordinate. -/
def A (f : Axis) (j : K) := 6*(2*f j - f (lo j) - f (up j))
/-- C19 difference operator on a coordinate pair. -/
def B (f : Pair) (j k : K) :=
  20*f j k - 4*(f (lo j) k + f (up j) k + f j (lo k) + f j (up k)) -
    (f (lo j) (lo k) + f (lo j) (up k) + f (up j) (lo k) + f (up j) (up k))

/-- Integer form of the full C19 difference operator. -/
def ZL (g : Site → ℤ) (i : Site) :=
  ∑ d : C19Neighbor, Stage2.Stencil.c19IntegerWeight d * (g i - g (nb i d))

theorem line_lap (f : Axis) (i : Site) : ZL (line f) i = line (A f) i := by
  have h (x : ℤ) : f (fold8 (x-1)) + f (fold8 (x+1)) =
      f (lo (fold8 x)) + f (up (fold8 x)) := by
    rcases folded x with ⟨l, r⟩|⟨l, r⟩ <;> rw [l, r]; ring
  unfold ZL Stage2.Stencil.c19IntegerWeight
  simp [line, idx, nb, infiniteGeometry, c19Coord, LeanDirac.c19Coord,
    Fin.sum_univ_succ, A, ← sub_eq_add_neg]
  linear_combination -6 * h (i 0) -6 * h (i 1) -6 * h (i 2)

/-- Two-coordinate difference before identifying reflected neighbours. -/
def raw (f : Pair) (x y : ℤ) :=
  20*f (fold8 x) (fold8 y) -
    4*(f (fold8 (x-1)) (fold8 y) + f (fold8 (x+1)) (fold8 y) +
       f (fold8 x) (fold8 (y-1)) + f (fold8 x) (fold8 (y+1))) -
    (f (fold8 (x-1)) (fold8 (y-1)) + f (fold8 (x-1)) (fold8 (y+1)) +
     f (fold8 (x+1)) (fold8 (y-1)) + f (fold8 (x+1)) (fold8 (y+1)))

theorem raw_eq (f : Pair) (x y : ℤ) : raw f x y = B f (fold8 x) (fold8 y) := by
  unfold raw B
  rcases folded x with ⟨a, b⟩|⟨a, b⟩ <;>
    rcases folded y with ⟨c, d⟩|⟨c, d⟩ <;> rw [a, b, c, d] <;> ring

theorem pair_lap (f : Pair) (i : Site) : ZL (pairs f) i = pairs (B f) i := by
  unfold pairs idx
  rw [← raw_eq, ← raw_eq, ← raw_eq]
  unfold ZL Stage2.Stencil.c19IntegerWeight
  simp [nb, infiniteGeometry, c19Coord, LeanDirac.c19Coord,
    Fin.sum_univ_succ, raw, ← sub_eq_add_neg]
  ring

end Dent.Transient
