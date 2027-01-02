/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Grid
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Ink
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Rect

/-! # Windows of rectangles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

open scoped Classical in
/-- Palette color jointly over mutable axes. -/
abbrev Key := Square s L.H (L.U*L.V)

open scoped Classical in
/-- The moment `k ↦ L.r * (if k ∈ s.axes then B.w k / L.U else B.w k)`. -/
def wx : Mom ι := fun k => L.r * (if k ∈ s.axes then B.w k / L.U else B.w k)
open scoped Classical in
/-- The moment `k ↦ B.t * L.wx k`. -/
def wy : Mom ι := fun k => B.t * L.wx k
open scoped Classical in
/-- The moment `k ↦ (1 + B.t) * L.wx k`. -/
def wz : Mom ι := fun k => (1+B.t)*L.wx k

variable (a : L.Key)

open scoped Classical in
/-- The moment equal to the knot of the ink `x` at an axis `k`, and `0` elsewhere. -/
def dx : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.x (a ⟨k,h⟩)) else 0

open scoped Classical in
/-- The moment equal to the knot of the ink `z` at an axis `k`, and `0` elsewhere. -/
def dz : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.z (a ⟨k,h⟩)) else 0

open scoped Classical in
/-- The rectangle of widths `L.wx` centered at `B.C j + L.dx a`. -/
def X (j : B.J) := rect (B.C j + L.dx a) L.wx
open scoped Classical in
/-- The rectangle of widths `L.wy` centered at `B.D + L.dz a - L.dx a`. -/
def Y := rect (B.D + L.dz a - L.dx a) L.wy
open scoped Classical in
/-- The rectangle of widths `L.wz` centered at `B.C j + B.D + L.dz a`. -/
def Z (j : B.J) := rect (B.C j + B.D + L.dz a) L.wz

variable {L a} {j : B.J} {p q : Mom ι}

open scoped Classical in
/-- All matching sums land. Further, `x_pin`, `z_pin` give strict nearest
knot conditions, and `z_interior` ensures strictness for Z coverage. -/
lemma add (hp : p ∈ L.X a j) (hq : q ∈ L.Y a) : p+q ∈ L.Z a j := by
  intro k
  have h := hp k
  have h' := hq k
  simp only [Pi.add_apply,Pi.sub_apply,wy,wz,abs_le] at h h' ⊢
  constructor <;> linarith

namespace Good

variable (g : L.Good)
include g

open scoped Classical in
lemma facts (k) :
    0 < s.P ∧ s.P ≤ L.V ∧ (1+B.t)*L.V ≤ L.U ∧
    0 < B.t ∧ 0 < L.r ∧ L.r < 1 ∧ 0 < B.w k :=
  ⟨g.spec.P_pos,g.v,g.u,g.block.t_pos,g.r_pos,g.r_lt,g.block.w_pos k⟩

open scoped Classical in
lemma wx_pos (k) : 0 < L.wx k := by unfold wx; split <;> cash [g.facts k]

open scoped Classical in
lemma wy_pos (k) : 0 < L.wy k := mul_pos g.block.t_pos (g.wx_pos _)

open scoped Classical in
lemma x_pin (hp : p ∈ L.X a j) (k : s.axes) :
    |p k - B.C j k - knot (B.w k) (Ink.x (a k))| < B.w k/L.U/2 := by
  have h := hp k
  simp [dx,wx,← sub_sub] at h
  cash [g.facts k]

open scoped Classical in
lemma wfit (k) :
    (1+B.t) * (L.r * (B.w k / L.U)) < B.w k / L.V ∧
    B.t * (L.r * (B.w k / L.U)) < B.w k / L.V := by
  have f := g.facts k
  have wp : 0 < B.w k := g.block.w_pos k
  have up : 0 < (L.U:ℝ) := by cash
  have vp : 0 < (L.V:ℝ) := by cash
  constructor <;> field_simp <;> cash

open scoped Classical in
lemma z_pin (hp : p ∈ L.Z a j) (k : s.axes) :
    |p k - (B.C j k + B.D k) - knot (B.w k) (Ink.z (a k))| < B.w k/L.V/2 := by
  have h := hp k
  simp [dz,wz,wx] at h
  rw [sub_sub]
  refine h.trans_lt ?_
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr (g.wfit k).1

open scoped Classical in
lemma x_dom (hp : p ∈ L.X a j) : p ∈ B.bx j := by
  intro k
  by_cases hk : k ∈ s.axes
  · have vp := g.x_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.x (a ⟨k,hk⟩))
    dsimp only at vp
    cash
  · have h := hp k
    simp [dx,wx,hk] at h
    cash [g.facts k]

open scoped Classical in
lemma z_interior (hp : p ∈ L.Z a j) : p ∈ interior (B.bz s j) := by
  refine rect_interior.mpr fun k => ?_
  by_cases hk : k ∈ s.axes
  · have vp := g.z_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.z (a ⟨k,hk⟩))
    dsimp only at vp
    simp only [Pi.add_apply, Block.wz, hk, ↓reduceIte, gt_iff_lt]
    cash
  · have h := hp k
    simp only [Pi.add_apply, dz, hk, ↓reduceDIte, add_zero, wz, wx, ↓reduceIte, Block.wz,
        gt_iff_lt] at h ⊢
    cash [g.facts k]

open scoped Classical in
lemma z_dom (hp : p ∈ L.Z a j) : p ∈ B.bz s j :=
  interior_subset (g.z_interior hp)

open scoped Classical in
lemma y_dom (hp : p ∈ L.Y a) : p ∈ B.by' s := by
  intro k
  have h := hp k
  have f := g.facts k
  by_cases hk : k ∈ s.axes
  · have d := Ink.close (a ⟨k,hk⟩) (g.block.w_pos k)
    simp only [Pi.sub_apply, Pi.add_apply, dz, hk, ↓reduceDIte, dx, wy, wx, ↓reduceIte, Block.wy,
        ge_iff_le] at h ⊢
    have := g.wfit k
    have vp : B.w k/L.V ≤ B.w k/s.P := by cash
    have up : B.w k/L.U ≤ B.w k/s.P := by cash only [f]
    replace this := this.2.trans_le vp
    rw [mul_div_assoc]
    rw [abs_le] at h d ⊢
    constructor <;> linarith only [vp,up,this,h,d]
  · simp only [Pi.sub_apply, Pi.add_apply, dz, hk, ↓reduceDIte, add_zero, dx, sub_zero, wy, wx,
        ↓reduceIte, Block.wy, ge_iff_le] at h ⊢
    cash

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
