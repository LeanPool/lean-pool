/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiGeometry
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.CharP.Frobenius

/-! # Face Parity -/

@[expose] public section

namespace U1.OpenFace
noncomputable section

variable {K : Type*} [Field K] [χ : CharP K 2]

/-- The normal column variable in the triangular decoder; at the physical label x=t. -/
def zVar (x : K) : K :=
  x ^ 2 + x + 1

/-- The parent target base y=1+x in the open negative-y face. -/
def yVar (x : K) : K :=
  x + 1

/-- One of the four parity classes of fine columns, relative to the coarse t² variable. -/
def parityFactor (x : K) (i : Fin 4) : K :=
  match i.val with
  | 0 => 1
  | 1 => x
  | 2 => zVar x
  | _ => x * zVar x

/-- Coarse monomial with both exponents allowed to be negative. -/
def coarseMonomial (x : K) (p : ℤ × ℤ) : K :=
  (x ^ 2) ^ p.1 * ((zVar x) ^ 2) ^ p.2

/-- Explicit first and second lists of Laurent shifts for each of the six parity-class pairs.
The flag e chooses y³ instead of y². Invalid ordered pairs are deliberately empty. -/
def pairShifts (i j : Fin 4) (e : Bool) : List (ℤ × ℤ) × List (ℤ × ℤ) :=
  match i.val, j.val, e with
  | 0, 1, false => ([(0, 0), (1, 0)], [])
  | 0, 1, true => ([(0, 0), (1, 0)], [(0, 0), (1, 0)])
  | 0, 2, false => ([(0, 0), (1, 0)], [])
  | 0, 2, true => ([(1, 0), (2, 0)], [(0, 0), (1, 0)])
  | 0, 3, false => ([(0, 0), (1, 0)], [])
  | 0, 3, true => ([(0, 0)], [(0, 0)])
  | 1, 2, false => ([(0, 0)], [(0, 0)])
  | 1, 2, true => ([(1, 0)], [(0, 0)])
  | 1, 3, false => ([(-1, 0), (1, 0)], [(-1, 0), (0, 0)])
  | 1, 3, true => ([(-1, 0), (0, 0)], [(-1, 0), (0, 0)])
  | 2, 3, false => ([(0, -1), (2, -1)], [(0, -1), (1, -1)])
  | 2, 3, true => ([(0, -1), (1, -1)], [(1, -1), (2, -1)])
  | _, _, _ => ([], [])

/-- The residual factor at a dyadic refinement is y² or y³. -/
def residualFactor (x : K) (e : Bool) : K :=
  (yVar x) ^ (if e then 3 else 2 : ℕ)

theorem pairShifts_box (i j : Fin 4) (e : Bool) (p : ℤ × ℤ)
    (hp : p ∈ (pairShifts i j e).1 ++ (pairShifts i j e).2) :
    -1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 := by
  fin_cases i <;> fin_cases j <;> cases e <;> simp_all [pairShifts] <;> aesop

include χ in
/-- Every allowed pair expresses the exact residual factor over the displayed coarse Laurent
shifts. In particular no inverse of 1+x² is used. -/
theorem residual_eq_pair (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (i j : Fin 4) (hij : i < j)
    (e : Bool) :
    residualFactor x e =
      ((pairShifts i j e).1.map (fun p => coarseMonomial x p * parityFactor x i)).sum +
        ((pairShifts i j e).2.map (fun p => coarseMonomial x p * parityFactor x j)).sum :=
  by
  fin_cases i <;> fin_cases j <;> cases e <;> norm_num at hij <;>
            norm_num [pairShifts, residualFactor, yVar, parityFactor, coarseMonomial] <;>
          field_simp [hx, hz] <;>
        simp only [zVar] at * <;>
      ring_nf <;>
    reduce_mod_char!

end
end U1.OpenFace
