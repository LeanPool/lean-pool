/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Statement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Analysis.Convex.Topology

/-! # Signed area and triangles

`ccw p q r` is twice the signed area of the triangle `p q r`. `cr p q x` is 1 if the edge `p → q`
passes below `x` from left to right, -1 if it passes below `x` from right to left, and otherwise 0.
Added over the three sides of a counterclockwise triangle it gives 1 inside and 0 outside (`tri_cr`,
for a point that lies on no line through a side and not straight above or below a corner).

The signed area and triangle crossing material adapts `Rooms/Cutting.lean` and `Rooms/Tile.lean`,
and `ccw_combo` adapts `Rooms/Limit.lean`, from Nicholas Amirsoleimani's Apache-2.0 formalization
of Shermer's conjecture for orthogonal polygons at revision
`ef2b274f337d26cc9b72b147fbf4c7d1db659dc2`. -/

@[expose] public section

namespace VertexGuards

/-- Twice the signed area of the triangle `p q r`: positive if `r` is left of `p → q`. -/
def ccw (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem ccw_combo (p q v x : Pt) {a b : ℝ} (h : a + b = 1) :
    ccw p q (a • v + b • x) = a * ccw p q v + b * ccw p q x := by
  obtain rfl : a = 1 - b := by linarith
  simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] theorem ccw_self_left (p q : Pt) : ccw p q p = 0 := by simp only [ccw]; ring
@[simp] theorem ccw_self_right (p q : Pt) : ccw p q q = 0 := by simp only [ccw]; ring
@[simp] theorem ccw_same (p q : Pt) : ccw p p q = 0 := by simp only [ccw]; ring

theorem continuous_ccw (p q : Pt) : Continuous fun x => ccw p q x := by
  unfold ccw; fun_prop

open Classical in
/-- 1 if the edge `p → q` passes below `x` from left to right, -1 if from right to left, otherwise 0
-/
noncomputable def cr (p q x : Pt) : ℤ :=
  (if p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x then 1 else 0) -
  (if q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0 then 1 else 0)

theorem ccw_swap (p q x : Pt) : ccw q p x = - ccw p q x := by simp only [ccw]; ring

theorem ccw_rot (p q x : Pt) : ccw q x p = ccw p q x := by simp only [ccw]; ring

theorem ccw_add (p q r x : Pt) : ccw p q x + ccw q r x + ccw r p x = ccw p q r := by
  simp only [ccw]; ring

theorem ccw_bary (p q r x : Pt) :
    ccw q r x * (p.1 - x.1) + ccw r p x * (q.1 - x.1) + ccw p q x * (r.1 - x.1) = 0 := by
  simp only [ccw]; ring

theorem cr_swap (p q x : Pt) : cr q p x = - cr p q x := by
  simp only [cr, ccw_swap p q x]
  simp only [Left.neg_pos_iff, Left.neg_neg_iff]
  ring

theorem cr_vert {p q x : Pt} (h : p.1 = q.1) : cr p q x = 0 := by
  have h1 : ¬ (p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x) := fun ⟨a, b, _⟩ => by linarith
  have h2 : ¬ (q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0) := fun ⟨a, b, _⟩ => by linarith
  simp [cr, h1, h2]

/-- `x` lies strictly inside the triangle. -/
def InTri (p q r x : Pt) : Prop := 0 < ccw p q x ∧ 0 < ccw q r x ∧ 0 < ccw r p x

open Classical in
theorem tri_aux {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : p.1 < x.1) (hq : x.1 < q.1) (hr : x.1 < r.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have e1 := ccw_add p q r x
  have e2 := ccw_bary p q r x
  have c2 : cr q r x = 0 := by
    have k1 : ¬ (q.1 < x.1 ∧ x.1 < r.1 ∧ 0 < ccw q r x) := fun h => lt_asymm hq h.1
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < q.1 ∧ ccw q r x < 0) := fun h => lt_asymm hr h.1
    simp [cr, k1, k2]
  have c1 : cr p q x = if 0 < ccw p q x then 1 else 0 := by
    have k2 : ¬ (q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0) := fun h => lt_asymm hq h.1
    simp [cr, k2, hp, hq]
  have c3 : cr r p x = - if ccw r p x < 0 then 1 else 0 := by
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < p.1 ∧ 0 < ccw r p x) := fun h => lt_asymm hr h.1
    simp [cr, k2, hp, hr]
  rw [c1, c2, c3]
  simp only [InTri]
  rcases lt_or_gt_of_ne h1 with g | g <;> rcases lt_or_gt_of_ne h3 with b | b
  · exfalso
    have : ccw q r x < 0 := by
      by_contra hc
      have hc' : 0 < ccw q r x := lt_of_le_of_ne (not_lt.1 hc) h2.symm
      nlinarith [mul_pos hc' (sub_pos.2 hp), mul_pos (neg_pos.2 b) (sub_pos.2 hq),
        mul_pos (neg_pos.2 g) (sub_pos.2 hr)]
    linarith
  · simp [not_lt.2 g.le, not_lt.2 b.le]
  · simp [g, b, not_lt.2 b.le]
  · have : 0 < ccw q r x := by
      by_contra hc
      have hc' : ccw q r x < 0 := lt_of_le_of_ne (not_lt.1 hc) h2
      nlinarith [mul_pos (neg_pos.2 hc') (sub_pos.2 hp), mul_pos b (sub_pos.2 hq),
        mul_pos g (sub_pos.2 hr)]
    simp [g, b, not_lt.2 b.le, this]

open Classical in
theorem tri_aux' {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : x.1 < p.1) (hq : q.1 < x.1) (hr : r.1 < x.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have e1 := ccw_add p q r x
  have e2 := ccw_bary p q r x
  have c2 : cr q r x = 0 := by
    have k1 : ¬ (q.1 < x.1 ∧ x.1 < r.1 ∧ 0 < ccw q r x) := fun h => lt_asymm hr h.2.1
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < q.1 ∧ ccw q r x < 0) := fun h => lt_asymm hq h.2.1
    simp [cr, k1, k2]
  have c1 : cr p q x = - if ccw p q x < 0 then 1 else 0 := by
    have k2 : ¬ (p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x) := fun h => lt_asymm hq h.2.1
    simp [cr, k2, hp, hq]
  have c3 : cr r p x = if 0 < ccw r p x then 1 else 0 := by
    have k2 : ¬ (p.1 < x.1 ∧ x.1 < r.1 ∧ ccw r p x < 0) := fun h => lt_asymm hr h.2.1
    simp [cr, k2, hp, hr]
  rw [c1, c2, c3]
  simp only [InTri]
  rcases lt_or_gt_of_ne h1 with g | g <;> rcases lt_or_gt_of_ne h3 with b | b
  · exfalso
    have : ccw q r x < 0 := by
      by_contra hc
      have hc' : 0 < ccw q r x := lt_of_le_of_ne (not_lt.1 hc) h2.symm
      nlinarith [mul_pos hc' (sub_pos.2 hp), mul_pos (neg_pos.2 b) (sub_pos.2 hq),
        mul_pos (neg_pos.2 g) (sub_pos.2 hr)]
    linarith
  · simp [g, b, not_lt.2 g.le]
  · simp [not_lt.2 g.le, not_lt.2 b.le]
  · have : 0 < ccw q r x := by
      by_contra hc
      have hc' : ccw q r x < 0 := lt_of_le_of_ne (not_lt.1 hc) h2
      nlinarith [mul_pos (neg_pos.2 hc') (sub_pos.2 hp), mul_pos b (sub_pos.2 hq),
        mul_pos g (sub_pos.2 hr)]
    simp [g, b, not_lt.2 g.le, this]

open Classical in
theorem tri_cr {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : p.1 ≠ x.1) (hq : q.1 ≠ x.1) (hr : r.1 ≠ x.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have r1 : InTri q r p x ↔ InTri p q r x := by simp only [InTri]; tauto
  have r2 : InTri r p q x ↔ InTri p q r x := by simp only [InTri]; tauto
  have D1 : 0 < ccw q r p := by rw [ccw_rot]; exact hD
  have D2 : 0 < ccw r p q := by rw [ccw_rot, ccw_rot]; exact hD
  have e2 := ccw_bary p q r x
  have e1 := ccw_add p q r x
  rcases lt_or_gt_of_ne hp with a | a <;> rcases lt_or_gt_of_ne hq with b | b <;>
    rcases lt_or_gt_of_ne hr with d | d
  · -- all corners left of `x`
    have : ¬ InTri p q r x := fun ⟨t1, t2, t3⟩ => by
      nlinarith [mul_pos t1 (sub_pos.2 d), mul_pos t2 (sub_pos.2 a), mul_pos t3 (sub_pos.2 b)]
    simp [cr, this, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 d.le]
  · rw [← r2, ← tri_aux' D2 h3 h1 h2 d a b]; ring
  · rw [← r1, ← tri_aux' D1 h2 h3 h1 b d a]; ring
  · exact tri_aux hD h1 h2 h3 a b d
  · exact tri_aux' hD h1 h2 h3 a b d
  · rw [← r1, ← tri_aux D1 h2 h3 h1 b d a]; ring
  · rw [← r2, ← tri_aux D2 h3 h1 h2 d a b]; ring
  · have : ¬ InTri p q r x := fun ⟨t1, t2, t3⟩ => by
      nlinarith [mul_pos t1 (sub_pos.2 d), mul_pos t2 (sub_pos.2 a), mul_pos t3 (sub_pos.2 b)]
    simp [cr, this, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 d.le]

theorem ccw_rot' (p q x : Pt) : ccw x p q = ccw p q x := by simp only [ccw]; ring

theorem InTri.rot {p q r x : Pt} (h : InTri p q r x) : InTri q r p x := ⟨h.2.1, h.2.2, h.1⟩

theorem InTri.area {p q r x : Pt} (h : InTri p q r x) : 0 < ccw p q r := by
  rw [← ccw_add p q r x]; linarith [h.1, h.2.1, h.2.2]

theorem isOpen_inTri (p q r : Pt) : IsOpen {x | InTri p q r x} :=
  (isOpen_lt continuous_const (continuous_ccw p q)).inter
    ((isOpen_lt continuous_const (continuous_ccw q r)).inter
      (isOpen_lt continuous_const (continuous_ccw r p)))

/-- The closed triangle `p q r` (if `0 < ccw p q r`). -/
def CTri (p q r : Pt) : Set Pt := {x | 0 ≤ ccw p q x ∧ 0 ≤ ccw q r x ∧ 0 ≤ ccw r p x}

theorem isClosed_cTri (p q r : Pt) : IsClosed (CTri p q r) :=
  (isClosed_le continuous_const (continuous_ccw p q)).inter
    ((isClosed_le continuous_const (continuous_ccw q r)).inter
      (isClosed_le continuous_const (continuous_ccw r p)))

theorem cTri_rot {p q r : Pt} : CTri q r p = CTri p q r := by
  ext x; simp only [CTri, Set.mem_ofPred_eq]; tauto

/-- `x` is the mean of `p, q, r` with the three small areas as weights. -/
theorem bary {p q r : Pt} (h : ccw p q r ≠ 0) (x : Pt) :
    x = (ccw q r x / ccw p q r) • p + (ccw r p x / ccw p q r) • q + (ccw p q x / ccw p q r) • r :=
      by
  have e := ccw_add p q r x
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> simp only [ccw] <;> ring

/-- A point of the closed triangle on the line `p q` is on the side `p q`. -/
theorem mem_side {p q r x : Pt} (h : 0 < ccw p q r) (hx : x ∈ CTri p q r) (h0 : ccw p q x = 0) :
    x ∈ segment ℝ p q := by
  have e := ccw_add p q r x
  refine ⟨ccw q r x / ccw p q r, ccw r p x / ccw p q r, div_nonneg hx.2.1 h.le,
    div_nonneg hx.2.2 h.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h.ne']; linarith
  · conv_rhs => rw [bary h.ne' x]
    rw [h0]; simp

theorem inTri_of_cTri {p q r x : Pt} (h : 0 < ccw p q r) (hx : x ∈ CTri p q r)
    (h1 : x ∉ segment ℝ p q) (h2 : x ∉ segment ℝ q r) (h3 : x ∉ segment ℝ r p) : InTri p q r x := by
  refine ⟨lt_of_le_of_ne hx.1 fun e => h1 (mem_side h hx e.symm),
    lt_of_le_of_ne hx.2.1 fun e => h2 ?_, lt_of_le_of_ne hx.2.2 fun e => h3 ?_⟩
  · refine mem_side (r := p) (by rwa [ccw_rot]) ?_ e.symm
    rwa [cTri_rot]
  · refine mem_side (r := q) (by rwa [ccw_rot']) ?_ e.symm
    rwa [← cTri_rot]

theorem ccw_seg {a b x : Pt} (h : x ∈ segment ℝ a b) : ccw a b x = 0 := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := h
  rw [ccw_combo _ _ _ _ hst]; simp

end VertexGuards
