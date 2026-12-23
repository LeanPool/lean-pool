/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Checker

/-! # The case of two T-type axes -/

@[expose] public section

namespace Sept
noncomputable section
namespace TT
variable {E : Type} [Field E] [CharP E 2]

/-- The coefficient of the quadratic constraint for a pair of T-type sign choices. -/
def m (r l i j : E) := r + i + (l + j)
/-- The constant coefficient of the quadratic constraint for a pair of T-type sign choices. -/
def d (r s l j : E) := l + j + r + s

/-- The first resultant coefficient used in the T-type sign-group constraints. -/
def aa (r s l i j : E) :=
  let k := r + i
  let z := l + j
  let p := r ^ 4 + r ^ 2 + i * (r ^ 2 + r)
  let c := k * r + z * s + k
  let M := m r l i j
  let D := d r s l j
  p + j * (l ^ 2 + l) + k * M * (1 + M * D) + c * M ^ 2 + r * M ^ 3
/-- The second resultant coefficient used in the T-type sign-group constraints. -/
def bb (r s l i j : E) :=
  let k := r + i
  let z := l + j
  let c := k * r + z * s + k
  let C := k ^ 2 * r ^ 2 + z ^ 2 * s ^ 2 + z * s + r
  let M := m r l i j
  let D := d r s l j
  C + j * (l ^ 2 + l) + k * D ^ 3 + c * D ^ 2 + r * (D + M * D ^ 2)
/-- The polynomial constraint for a nonempty T-type sign group. -/
def sg (r s l q i j : E) :=
  let A := aa r s l i j + q
  let B := bb r s l i j + q
  (m r l i j) ^ 4 * B ^ 2 + A * B + (d r s l j) ^ 4 * A ^ 2

/-- The necessary resultant constraints for a T-type sign group of size one or two. -/
def need (n : ℕ) (r s l q i j : E) : Prop :=
  (n = 1 → sg r s l q i j = 0) ∧
  (n = 2 → (aa r s l i j + q = 0 ∧ bb r s l i j + q = 0 ∧ m r l i j ≠ 0))

/-- The simultaneous necessary constraints for the four T-type sign groups. -/
def casesTT (a b c d : ℕ) (r s l q : E) : Prop :=
  need a r s l q 0 0 ∧ need b r s l q 0 1 ∧ need c r s l q 1 0 ∧ need d r s l q 1 1

omit [CharP E 2] in
theorem cancel_target (x h : E) (hh : h ≠ 0) (e : (h * x) ^ 2 = 0) : x = 0 := by
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp e)).resolve_left hh

end TT
end
end Sept
