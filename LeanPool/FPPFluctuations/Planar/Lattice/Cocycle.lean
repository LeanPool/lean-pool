/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

public import LeanPool.FPPFluctuations.Planar.Lattice.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# The crossing cocycle

The winding number of a lattice curve around a unit square is computed by counting signed
crossings of an upward vertical half-line (`crossing`). This file isolates the two jump
relations satisfied by such counts, as an abstract pair `IsWindingPair W N` of a function `W`
on unit squares (indexed by lower-left corners) and an antisymmetric function `N` on directed
edges (the net number of traversals). From these relations alone:

* the four unit squares at a vertex untouched by the curve have the same value, and adjacent
  untouched vertices have the same value (`IsWindingPair.eq_of_adj`);
* at a vertex where the curve turns once, entering from `a` and leaving towards `c`, the
  squares strictly counterclockwise from `c` to `a` share one value and the others have that
  value minus one (`IsWindingPair.face_eq_of_turn`); in particular the squares to the left of
  two consecutive steps have the same value (`IsWindingPair.leftFace_eq_of_turn`).

Ported from nitromannitol/FPP-Geodesics@9e730be: AhlbergHoffman/Infra/Planar/Cocycle.lean
-/

@[expose] public section

namespace FPPFluctuations.Planar

/-- Signed crossing of the step `p → q` with the upward vertical half-line from the centre of the
unit square `[z.1, z.1 + 1] × [z.2, z.2 + 1]`: `+1` for a westward step above that centre, `-1`
for an eastward one, `0` otherwise. -/
def crossing (p q z : ℤ × ℤ) : ℤ :=
  if p.2 = q.2 ∧ z.2 < p.2 then
    if p.1 = z.1 + 1 ∧ q.1 = z.1 then 1 else if p.1 = z.1 ∧ q.1 = z.1 + 1 then -1 else 0
  else 0

/-- Net traversal of the edge `x → y` by the step `p → q`: `1`, `-1` or `0`. -/
def stepNet (x y p q : ℤ × ℤ) : ℤ :=
  (if p = x ∧ q = y then 1 else 0) - (if p = y ∧ q = x then 1 else 0)

/-- Indicator of the vertical half-line `{(z.1 + 1, t) : t > z.2}`. -/
def colAbove (z x : ℤ × ℤ) : ℤ := if x.1 = z.1 + 1 ∧ z.2 < x.2 then 1 else 0

/-- Indicator of the half-plane `{s ≥ z.1 + 1}`. -/
def colRight (z x : ℤ × ℤ) : ℤ := if z.1 + 1 ≤ x.1 then 1 else 0

theorem stepNet_swap (x y p q : ℤ × ℤ) : stepNet y x p q = - stepNet x y p q := by
  unfold stepNet; ring

theorem stepNet_eq_zero_of_ne (x y p q : ℤ × ℤ) (hp : p ≠ x) (hq : q ≠ x) :
    stepNet x y p q = 0 := by
  simp [stepNet, hp, hq]

theorem crossing_sub_up (p q z : ℤ × ℤ) :
    crossing p q z - crossing p q (z + (0, 1)) = stepNet (z + (1, 1)) (z + (0, 1)) p q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨z1, z2⟩ := z
  simp only [crossing, stepNet, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  split_ifs <;> omega

theorem crossing_sub_right {p q : ℤ × ℤ} (h : squareLattice.Adj p q) (z : ℤ × ℤ) :
    crossing p q z - crossing p q (z + (1, 0)) =
      colAbove z p - colAbove z q + stepNet (z + (1, 0)) (z + (1, 1)) p q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨z1, z2⟩ := z
  rw [squareLattice_adj_iff] at h
  simp only at h
  simp only [crossing, colAbove, stepNet, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  split_ifs <;> omega

/-- Below every step, the crossing count is a difference of half-plane indicators. -/
theorem crossing_eq_colRight_sub {p q z : ℤ × ℤ} (h : squareLattice.Adj p q) (hz : z.2 < p.2) :
    crossing p q z = colRight z p - colRight z q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨z1, z2⟩ := z
  rw [squareLattice_adj_iff] at h
  simp only at h hz
  simp only [crossing, colRight]
  split_ifs <;> omega

theorem crossing_eq_zero_of_fst_eq {p q z : ℤ × ℤ} (h : p.1 = q.1) : crossing p q z = 0 := by
  unfold crossing
  split_ifs <;> omega

theorem crossing_eq_zero_of_snd_le {p q z : ℤ × ℤ} (h : p.2 ≤ z.2) : crossing p q z = 0 := by
  unfold crossing
  split_ifs <;> omega

theorem crossing_eq_zero_of_fst_ne {p q z : ℤ × ℤ}
    (h : p.1 ≠ z.1 ∧ p.1 ≠ z.1 + 1 ∨ q.1 ≠ z.1 ∧ q.1 ≠ z.1 + 1) : crossing p q z = 0 := by
  unfold crossing
  split_ifs <;> omega

theorem crossing_swap (p q z : ℤ × ℤ) : crossing q p z = - crossing p q z := by
  unfold crossing
  split_ifs <;> omega

/-! ### Winding pairs -/

/-- `W` on unit squares (indexed by lower-left corners) and `N` on directed edges satisfy the two
jump relations of a winding number, and `N` is antisymmetric. -/
structure IsWindingPair (W : ℤ × ℤ → ℤ) (N : ℤ × ℤ → ℤ × ℤ → ℤ) : Prop where
  up : ∀ z, W z - W (z + (0, 1)) = N (z + (1, 1)) (z + (0, 1))
  right : ∀ z, W z - W (z + (1, 0)) = N (z + (1, 0)) (z + (1, 1))
  antisymm : ∀ x y, N x y = - N y x

theorem IsWindingPair.sub {W W' : ℤ × ℤ → ℤ} {N N' : ℤ × ℤ → ℤ × ℤ → ℤ}
    (h : IsWindingPair W N) (h' : IsWindingPair W' N') :
    IsWindingPair (fun z => W z - W' z) (fun x y => N x y - N' x y) where
  up z := by have := h.up z; have := h'.up z; linarith
  right z := by have := h.right z; have := h'.right z; linarith
  antisymm x y := by rw [h.antisymm x y, h'.antisymm x y]; ring

/-- The four unit squares at a vertex `b`, in counterclockwise order starting with the
north-east one: square `i` lies between the directions `i` and `i + 1`. -/
def face (b : ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | 0 => b
  | 1 => b - (1, 0)
  | 2 => b - (1, 1)
  | 3 => b - (0, 1)

/-- The unit square to the left of the step `p → q`. -/
def leftFace (p q : ℤ × ℤ) : ℤ × ℤ := face p (dirIndex (q - p))

/-- The unit square to the right of the step `p → q`. -/
def rightFace (p q : ℤ × ℤ) : ℤ × ℤ := face p (dirIndex (q - p) - 1)

section WindingPair

variable {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ}

theorem IsWindingPair.face_step (hP : IsWindingPair W N) (b : ℤ × ℤ) (i : Fin 4) :
    W (face b i) = W (face b (i - 1)) + N b (b + unitVec i) := by
  fin_cases i
  · have h := hP.up (b - (0, 1))
    have e1 : b - (0, 1) + (0, 1) = b := by abel
    have e2 : b - (0, 1) + (1, 1) = b + (1, 0) := by ext <;> simp
    rw [e1, e2, hP.antisymm] at h
    simp only [face, unitVec]
    change W b = W (b - (0, 1)) + N b (b + (1, 0))
    linarith
  · have h := hP.right (b - (1, 0))
    have e1 : b - (1, 0) + (1, 0) = b := by abel
    have e2 : b - (1, 0) + (1, 1) = b + (0, 1) := by ext <;> simp
    rw [e1, e2] at h
    simp only [face, unitVec]
    change W (b - (1, 0)) = W b + N b (b + (0, 1))
    linarith
  · have h := hP.up (b - (1, 1))
    have e1 : b - (1, 1) + (0, 1) = b - (1, 0) := by ext <;> simp
    have e2 : b - (1, 1) + (1, 1) = b := by abel
    rw [e1, e2] at h
    simp only [face, unitVec]
    change W (b - (1, 1)) = W (b - (1, 0)) + N b (b + (-1, 0))
    have e3 : b + (-1, 0) = b - (1, 0) := by ext <;> simp; omega
    rw [e3]
    linarith
  · have h := hP.right (b - (1, 1))
    have e1 : b - (1, 1) + (1, 0) = b - (0, 1) := by ext <;> simp
    have e2 : b - (1, 1) + (1, 1) = b := by abel
    rw [e1, e2, hP.antisymm] at h
    simp only [face, unitVec]
    change W (b - (0, 1)) = W (b - (1, 1)) + N b (b + (0, -1))
    have e3 : b + (0, -1) = b - (0, 1) := by ext <;> simp; omega
    rw [e3]
    linarith

/-- At a vertex where the curve turns once (net `+1` towards direction `γ`, `-1` towards
direction `α`, `0` otherwise), a square strictly counterclockwise from `γ` to `α` has the value
of the square after `γ`, and every other square one less. -/
theorem turn_arith (α γ δ : Fin 4) (w : Fin 4 → ℤ) (hαγ : α ≠ γ)
    (hw : ∀ i, w i = w (i - 1) + ((if i = γ then 1 else 0) - (if i = α then 1 else 0))) :
    w δ = w γ - (if δ = γ ∨ sbtw γ δ α then 0 else 1) := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  have e0 : (0 : Fin 4) - 1 = 3 := rfl
  have e1 : (1 : Fin 4) - 1 = 0 := rfl
  have e2 : (2 : Fin 4) - 1 = 1 := rfl
  have e3 : (3 : Fin 4) - 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  fin_cases α <;> fin_cases γ <;> fin_cases δ <;>
    simp [Fin.ext_iff, Fin.sbtw_iff, Fin.lt_def] at h0 h1 h2 h3 hαγ ⊢ <;> omega

theorem untouched_arith (w : Fin 4 → ℤ) (hw : ∀ i, w i = w (i - 1)) (i : Fin 4) : w i = w 0 := by
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  have e1 : (1 : Fin 4) - 1 = 0 := rfl
  have e2 : (2 : Fin 4) - 1 = 1 := rfl
  have e3 : (3 : Fin 4) - 1 = 2 := rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  fin_cases i
  · rfl
  · exact h1
  · exact h2.trans h1
  · exact h3.trans (h2.trans h1)

/-- At a vertex where the curve turns once (net `+1` towards direction `γ`, `-1` towards
direction `α`, `0` otherwise), a square strictly counterclockwise from `γ` to `α` has the value
of the square after `γ`, and every other square one less. -/
theorem IsWindingPair.face_eq_of_turn (hP : IsWindingPair W N) {b : ℤ × ℤ} {α γ : Fin 4}
    (hαγ : α ≠ γ)
    (hN : ∀ i, N b (b + unitVec i) = (if i = γ then 1 else 0) - (if i = α then 1 else 0))
    (δ : Fin 4) :
    W (face b δ) = W (face b γ) - (if δ = γ ∨ sbtw γ δ α then 0 else 1) :=
  turn_arith α γ δ (fun i => W (face b i)) hαγ fun i => by rw [hP.face_step b i, hN]

theorem IsWindingPair.face_eq_of_untouched (hP : IsWindingPair W N) {b : ℤ × ℤ}
    (hN : ∀ i, N b (b + unitVec i) = 0) (i : Fin 4) : W (face b i) = W b :=
  untouched_arith (fun i => W (face b i)) (fun i => by rw [hP.face_step b i, hN, add_zero]) i

/-- The square `face b δ` has the vertex `b + unitVec δ` as a corner. -/
theorem face_eq_face_add_unitVec (b : ℤ × ℤ) (δ : Fin 4) :
    face b δ = face (b + unitVec δ) (δ + 1) := by
  fin_cases δ <;> ext <;> simp [face, unitVec] <;> omega

/-- The value at an untouched neighbour `b + unitVec δ` is the value of `face b δ`. -/
theorem IsWindingPair.eq_face_of_untouched (hP : IsWindingPair W N) {b : ℤ × ℤ} {δ : Fin 4}
    (hN : ∀ i, N (b + unitVec δ) (b + unitVec δ + unitVec i) = 0) :
    W (b + unitVec δ) = W (face b δ) := by
  rw [face_eq_face_add_unitVec, hP.face_eq_of_untouched hN]

/-- Adjacent vertices untouched by the curve have the same value. -/
theorem IsWindingPair.eq_of_adj (hP : IsWindingPair W N) {y z : ℤ × ℤ}
    (hy : ∀ i, N y (y + unitVec i) = 0) (hz : ∀ i, N z (z + unitVec i) = 0)
    (h : squareLattice.Adj y z) : W y = W z := by
  obtain ⟨δ, rfl⟩ := adj_iff_exists_unitVec.1 h
  rw [hP.eq_face_of_untouched hz, hP.face_eq_of_untouched hy]

/-- Along a walk of untouched vertices the value is constant. -/
theorem IsWindingPair.eq_of_walk (hP : IsWindingPair W N) {y z : ℤ × ℤ}
    (p : squareLattice.Walk y z) (hp : ∀ v ∈ p.support, ∀ i, N v (v + unitVec i) = 0) :
    W y = W z := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [hP.eq_of_adj (hp a (by simp)) (hp b (by simp)) h]
    exact ih fun v hv => hp v (by simp [hv])

theorem sub_add_unitVec (a : ℤ × ℤ) (δ : Fin 4) : a - (a + unitVec δ) = unitVec (δ + 2) := by
  fin_cases δ <;> ext <;> simp [unitVec]

theorem face_dirIndex_sub_sub_one {a b : ℤ × ℤ} (h : squareLattice.Adj a b) :
    face a (dirIndex (b - a)) = face b (dirIndex (a - b) - 1) := by
  obtain ⟨δ, rfl⟩ := adj_iff_exists_unitVec.1 h
  rw [add_sub_cancel_left, sub_add_unitVec, dirIndex_unitVec, dirIndex_unitVec,
    face_eq_face_add_unitVec]
  congr 1
  fin_cases δ <;> rfl

end WindingPair

end FPPFluctuations.Planar
