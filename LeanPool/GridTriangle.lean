/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix and Giovanni Resta; proof and formalization by OpenAI Codex
-/

/- Original upstream license notice
MIT License

Copyright (c) 2026 @Fierthraix

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions.

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
-/

module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Frontend

/-!
# The largest triangle cut out by three grid lines

Source: url:https://github.com/Fierthraix/grid-triangle-maximum/tree/91d2ed877c8d24ba433962b5e3b108d89110dc09
Authors: Fierthraix, Giovanni Resta
Status: verified
Main declarations: `Grid.resta_maximum`
Tags: discrete-geometry, extremal-geometry
MSC: 52B10, 52C05
-/


/-!
# The largest triangle cut out by grid lines

An extremal geometry problem from Giovanni Resta's OEIS A234566.
N is the side length, so the grid has N + 1 points per side.
-/

public section

namespace Grid

/-- An integer direction or point vector. -/
structure Vec where
  /-- Horizontal coordinate. -/
  x : ℤ
  /-- Vertical coordinate. -/
  y : ℤ

/-- A line with equation v.x * X + v.y * Y = t. -/
structure Line where
  /-- Normal vector. -/
  v : Vec
  /-- Right-hand side of the line equation. -/
  t : ℤ

/-- The determinant of two integer vectors. -/
def det (a b : Vec) := a.x * b.y - a.y * b.x

/-- The width expression associated with a normal. -/
def W (N : ℤ) (a : Vec) := N * (|a.x| + |a.y|) - 2 * |a.x| * |a.y|

/-- The box constraint for a normal. -/
def Box (N : ℤ) (a : Vec) : Prop := |a.x| ≤ N ∧ |a.y| ≤ N

/-- The regularity condition for a normal. -/
def Reg (a : Vec) : Prop := (a.x = 0 → |a.y| ≤ 1) ∧ (a.y = 0 → |a.x| ≤ 1)

/-- The extremal square scale. -/
def L (N : ℤ) := N ^ 2 - 2 * N + 2

/-- The centered line offset. -/
def centered (N : ℤ) (a : Line) := 2 * a.t - N * (a.v.x + a.v.y)

/-- The signed triple determinant expression. -/
def triple (a b c : Line) :=
  a.t * det b.v c.v + b.t * det c.v a.v + c.t * det a.v b.v

/-- Pairwise nonparallel lines. -/
def Transversal (a b c : Line) : Prop :=
  det b.v c.v ≠ 0 ∧ det c.v a.v ≠ 0 ∧ det a.v b.v ≠ 0

/-- A nondegenerate triangle of lines. -/
def Valid (a b c : Line) : Prop :=
  det b.v c.v ≠ 0 ∧ det c.v a.v ≠ 0 ∧ det a.v b.v ≠ 0 ∧ triple a b c ≠ 0

theorem Lpos (N : ℤ) : 0 < L N := by
  unfold L
  nlinarith [sq_nonneg (N - 1)]

theorem detFlip (a b : Vec) : |det a b| = |det b a| := by
  rw [show det a b = -det b a by unfold det; ring, abs_neg]

private theorem abs_mul (u v : ℤ) : |u * v| = |u| * |v| := by
  apply (abs_eq (mul_nonneg (abs_nonneg u) (abs_nonneg v))).mpr
  rcases abs_choice u with hu | hu <;> rcases abs_choice v with hv | hv <;>
    rw [hu, hv] <;> simp [mul_neg, neg_mul]

@[simp] theorem abs_one : |(1 : ℤ)| = 1 := by norm_num

private theorem highScalar {N x y : ℤ} (hN : 3 ≤ N) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ N) (hr : x = 0 → y ≤ 1) :
    N * (x + y) - 2 * x * y ≤ L N ∨ (x = 1 ∧ y = N) := by
  unfold L
  by_cases he : x = 0
  · have hm := hr he
    subst x
    left
    nlinarith only [mul_nonneg (show 0 ≤ N by omega) (sub_nonneg.mpr hm),
      mul_nonneg (show 0 ≤ N - 1 by omega) (show 0 ≤ N - 2 by omega)]
  rcases le_total (2 * y) N with h | h
  · left
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h),
      sq_nonneg (N - 2 * y), sq_nonneg (N - 2)]
  · by_cases hy' : y = N
    · subst y
      by_cases hx' : x = 1
      · exact Or.inr ⟨hx', rfl⟩
      · left
        nlinarith only [mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ N by omega)]
    · left
      nlinarith only [mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ 2 * y - N by omega),
        mul_nonneg (show 0 ≤ N - 2 by omega) (show 0 ≤ N - 1 - y by omega)]

private theorem highShape {N : ℤ} (hN : 3 ≤ N) (a : Vec) (ha : Box N a) (ga : Reg a) :
    W N a ≤ L N ∨ (|a.x| = N ∧ |a.y| = 1) ∨ (|a.x| = 1 ∧ |a.y| = N) := by
  rcases le_total |a.x| |a.y| with h | h
  · rcases highScalar hN (abs_nonneg a.x) h ha.2 (fun he => ga.1 (abs_eq_zero.mp he))
      with hw | hs
    · exact Or.inl hw
    · exact Or.inr (Or.inr hs)
  · rcases highScalar hN (abs_nonneg a.y) h ha.1 (fun he => ga.2 (abs_eq_zero.mp he))
      with hw | hs
    · left
      calc
        W N a = N * (|a.y| + |a.x|) - 2 * |a.y| * |a.x| := by unfold W; ring
        _ ≤ L N := hw
    · exact Or.inr (Or.inl ⟨hs.2, hs.1⟩)

theorem width_le {N : ℤ} (hN : 3 ≤ N) (a : Vec) (ha : Box N a) (ga : Reg a) :
    W N a ≤ N ^ 2 - N := by
  rcases highShape hN a ha ga with hw | h | h
  · unfold L at hw
    omega
  · unfold W
    rw [h.1, h.2]
    exact le_of_eq (by ring)
  · unfold W
    rw [h.1, h.2]
    exact le_of_eq (by ring)

private theorem highSign {x A : ℤ} (h : |x| = A) : x = A ∨ x = -A := by
  rcases le_total 0 x with hx | hx
  · left
    rwa [abs_of_nonneg hx] at h
  · right
    rw [abs_of_nonpos hx] at h
    omega

private theorem highProducts {N x y : ℤ} (hN : 3 ≤ N) (hp : 1 ≤ |x - y|)
    (hq : |x - y| < 2 * N)
    (h : (|x| = N ∧ |y| = N) ∨ (|x| = N * N ∧ |y| = 1) ∨
      (|x| = 1 ∧ |y| = N * N)) : False := by
  have hdiff : x ≠ y := by
    intro e
    rw [e, sub_self, abs_zero] at hp
    omega
  have hlt := abs_lt.mp hq
  have hsq : 2 * N + 1 ≤ N * N := by nlinarith [sq_nonneg (N - 3)]
  rcases h with h | h | h <;>
    rcases highSign h.1 with hx | hx <;>
    rcases highSign h.2 with hy | hy <;> omega

theorem highBoundSharp {N : ℤ} (hN : 3 ≤ N) (a b : Vec) (ha : Box N a) (hb : Box N b)
    (ga : Reg a) (gb : Reg b) (hp : 1 ≤ |det a b|) (hq : |det a b| < 2 * N) :
    W N a ≤ L N ∨ W N b ≤ L N := by
  rcases highShape hN a ha ga with hw | hs
  · exact Or.inl hw
  rcases highShape hN b hb gb with hw | ht
  · exact Or.inr hw
  exfalso
  unfold det at hp hq
  apply highProducts hN hp hq
  rw [abs_mul, abs_mul]
  rcases hs with ⟨hax, hay⟩ | ⟨hax, hay⟩ <;>
    rcases ht with ⟨hbx, hby⟩ | ⟨hbx, hby⟩ <;> simp [hax, hay, hbx, hby]

theorem highBound {N : ℤ} (hN : 3 ≤ N) (a b : Vec) (ha : Box N a) (hb : Box N b)
    (ga : Reg a) (gb : Reg b) (hp : 1 ≤ |det a b|) (hq : |det a b| ≤ 3) :
    W N a ≤ L N ∨ W N b ≤ L N := by
  exact highBoundSharp hN a b ha hb ga gb hp (by omega)

/- In the (1,1,2) case, after changing signs the third normal is the
midpoint of the first two. Work directly with coordinate magnitudes. -/

private theorem apAbsChoice (u : ℤ) : |u| = u ∨ |u| = -u := by
  rcases le_total 0 u with h | h
  · exact Or.inl (abs_of_nonneg h)
  · exact Or.inr (abs_of_nonpos h)

private theorem apAbsSum (u v : ℤ) :
    |u + v| ≤ |u| + |v| ∧ (|u + v| ≤ |u| ∨ |u + v| ≤ |v| ∨ |u| + |v| ≤ |u + v|) := by
  refine ⟨abs_add_le _ _,?_⟩
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    rcases le_total 0 (u + v) with ht | ht <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hu,hv,ht] <;> omega

private theorem apCoord {N p q r x y z : ℤ}
    (hp : |p| = 1) (hq : |q| = 1) (hr : |r| = 2)
    (hx : |x| ≤ N) (hy : |y| ≤ N) (e : p * x + q * y + r * z = 0) :
    2 * |z| ≤ |x| + |y| ∧ (N < 2 * |z| → |x| + |y| ≤ 2 * |z|) := by
  have eq : p * x + q * y = -(r * z) := by omega
  have h := apAbsSum (p * x) (q * y)
  rw [eq, abs_neg, abs_mul, abs_mul, abs_mul, hp, hq, hr, one_mul, one_mul] at h
  omega

private theorem apUnit {u v : ℤ} (h : |u * v| = 1) : |u| = 1 ∧ |v| = 1 := by
  rw [abs_mul] at h
  have hu : 1 ≤ |u| := by
    by_contra! he
    rw [show |u| = 0 by have := abs_nonneg u; omega, zero_mul] at h
    omega
  have hv : 1 ≤ |v| := by
    by_contra! he
    rw [show |v| = 0 by have := abs_nonneg v; omega, mul_zero] at h
    omega
  have := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  constructor <;> nlinarith

private theorem apInterior {N s t u v : ℤ} (hN : 3 ≤ N)
    (h : |s * v - t * u| = 1) (hu : |u| ≤ N) (hs : |s| ≤ N)
    (hw : 2 * |s| ≤ |u| + N) : |s| ≤ N - 1 := by
  by_contra! he
  have eq : |s| = |u| := by omega
  have e : s = u ∨ s = -u := by
    rcases apAbsChoice s with ha | ha <;> rcases apAbsChoice u with hb | hb <;>
      rw [ha, hb] at eq <;> omega
  rcases e with e | e
  · rw [e, mul_comm t u, ← mul_sub] at h
    have := (apUnit h).1
    omega
  · rw [show s * v - t * u = s * (v + t) by rw [e]; ring] at h
    have := (apUnit h).1
    omega

private theorem apOuter {N x y s t : ℤ} (hN : 3 ≤ N)
    (hx : |x| ≤ N) (hy : |y| ≤ N) (h : |x * t - y * s| = 1) :
    N * (|x|+|y|) - 2 * |x| * |y| ≤ N ^ 2 - N := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul, zero_sub, abs_neg] at h
    rw [hx0, abs_zero, (apUnit h).1]
    nlinarith
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul, sub_zero] at h
    rw [hy0, abs_zero, (apUnit h).1]
    nlinarith
  have hxp : 1 ≤ |x| := by have := abs_pos.mpr hx0; omega
  have hyp : 1 ≤ |y| := by have := abs_pos.mpr hy0; omega
  by_cases e : 2 * |x| ≤ N
  · nlinarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hy),
      mul_nonneg (show 0 ≤ N by omega) (sub_nonneg.mpr hxp)]
  · nlinarith only [mul_nonneg (show 0 ≤ 2 * |x|-N by omega) (sub_nonneg.mpr hyp),
      mul_nonneg (show 0 ≤ N - 2 by omega) (sub_nonneg.mpr hx)]

private theorem apShort {N x y : ℤ} (hN : 3 ≤ N)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ N - 1) :
    N * (x + y) - 2 * x * y ≤ N ^ 2 - 3 * N + 4 ∨ (x = 1 ∧ y = N - 1) := by
  by_cases e : x = 1
  · by_cases f : y = N - 1
    · exact Or.inr ⟨e, f⟩
    left
    rw [e]
    nlinarith only [mul_nonneg (show 0 ≤ N - 2 by omega) (show 0 ≤ N - 2 - y by omega)]
  left
  by_cases p : 2 * x ≤ N
  · nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr hy),
      mul_nonneg (show 0 ≤ N - 2 by omega) (show 0 ≤ x - 2 by omega)]
  by_cases q : x = N - 1
  · rw [show y = N - 1 by omega, q]
    nlinarith
  nlinarith only [mul_nonneg (show 0 ≤ 2 * x - N by omega) (show 0 ≤ y - 1 by omega),
    mul_nonneg (show 0 ≤ N - 2 by omega) (show 0 ≤ N - 2 - x by omega)]

private theorem apMiddle {N x y s t : ℤ} (hN : 3 ≤ N)
    (hx : |x| ≤ N - 1) (hy : |y| ≤ N - 1) (h : |x * t - y * s| = 1) :
    N * (|x|+|y|) - 2 * |x| * |y| ≤ N ^ 2 - 3 * N + 4 ∨
    (|x| = N - 1 ∧ |y| = 1) ∨ (|y| = N - 1 ∧ |x| = 1) := by
  by_cases hx0 : x = 0
  · left
    rw [hx0, zero_mul, zero_sub, abs_neg] at h
    rw [hx0, abs_zero, (apUnit h).1]
    nlinarith [sq_nonneg (N - 2)]
  by_cases hy0 : y = 0
  · left
    rw [hy0, zero_mul, sub_zero] at h
    rw [hy0, abs_zero, (apUnit h).1]
    nlinarith [sq_nonneg (N - 2)]
  have hxp : 1 ≤ |x| := by have := abs_pos.mpr hx0; omega
  have hyp : 1 ≤ |y| := by have := abs_pos.mpr hy0; omega
  rcases le_total |x| |y| with e | e
  · rcases apShort hN hxp e hy with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Or.inr ⟨ht.2, ht.1⟩)
  · rcases apShort hN hyp e hx with ht | ht
    · left
      nlinarith only [ht]
    · exact Or.inr (Or.inl ⟨ht.2, ht.1⟩)

/-- When the middle normal has magnitudes (N−1,1), each outer width
lies below the same affine function of its first coordinate magnitude. -/
private theorem apAffine {N x y s t : ℤ} (hN : 3 ≤ N)
    (hs : |s| = N - 1) (ht : |t| = 1) (h : |s * y - t * x| = 1) :
    N * (|x|+|y|) - 2 * |x| * |y| ≤ N + (N - 2) * |x| := by
  by_cases e : 2 * |x| ≤ N
  · have hw := (apAbsSum (s * y - t * x) (t * x)).1
    rw [sub_add_cancel, h, abs_mul, abs_mul, hs, ht, one_mul] at hw
    have hy : |y| ≤ 1 := by
      by_contra! bad
      nlinarith only [hw, e, hN, mul_nonneg (show 0 ≤ N - 1 by omega)
        (show 0 ≤ |y|-2 by omega)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hy)]
  have hy : 1 ≤ |y| := by
    by_contra! bad
    have hz : y = 0 := abs_eq_zero.mp (by have := abs_nonneg y; omega)
    rw [hz, mul_zero, zero_sub, abs_neg, abs_mul, ht, one_mul] at h
    omega
  nlinarith only [mul_nonneg (show 0 ≤ 2 * |x|-N by omega) (sub_nonneg.mpr hy)]

theorem apBound {N : ℤ} (hN : 3 ≤ N) (a b c : Vec)
    (ha : Box N a) (hb : Box N b) (hc : Box N c)
    (hp : |det b c| = 1) (hq : |det c a| = 1) (hr : |det a b| = 2) :
    W N a + W N b + 2 * W N c ≤ 4 * L N := by
  have ex := apCoord hp hq hr ha.1 hb.1 (z := c.x) (by unfold det; ring)
  have ey := apCoord hp hq hr ha.2 hb.2 (z := c.y) (by unfold det; ring)
  unfold det at hp hq
  have hca : |c.y * a.x - c.x * a.y| = 1 := by rw [abs_sub_comm]; exact hq
  have hcb : |c.x * b.y - c.y * b.x| = 1 := by
    rw [abs_sub_comm, mul_comm c.y, mul_comm c.x]
    exact hp
  have hcb' : |c.y * b.x - c.x * b.y| = 1 := by rw [abs_sub_comm]; exact hcb
  have hx := apInterior hN hq ha.1 hc.1 (ex.1.trans (add_le_add le_rfl hb.1))
  have hy := apInterior hN hca ha.2 hc.2 (ey.1.trans (add_le_add le_rfl hb.2))
  unfold W L
  rcases apMiddle hN hx hy hq with small | ⟨cx, cy⟩ | ⟨cy, cx⟩
  · have hac : |a.x * c.y - a.y * c.x| = 1 := by
      rw [mul_comm a.x, mul_comm a.y]
      exact hca
    have wa := apOuter hN ha.1 ha.2 hac
    have wb := apOuter hN hb.1 hb.2 hp
    omega
  · have wa := apAffine hN cx cy hq
    have wb := apAffine hN cx cy hcb
    have sum := ex.2 (by omega)
    rw [cx] at sum
    rw [cx, cy]
    nlinarith only [wa, wb, mul_nonneg (show 0 ≤ N - 2 by omega) (sub_nonneg.mpr sum)]
  · have wa := apAffine hN cy cx hca
    have wb := apAffine hN cy cx hcb'
    have sum := ey.2 (by omega)
    rw [cy] at sum
    rw [cx, cy]
    nlinarith only [wa, wb, mul_nonneg (show 0 ≤ N - 2 by omega) (sub_nonneg.mpr sum)]

-- The three unit minors give a signed relation in each coordinate.
private theorem unit_absSum {u v w : ℤ} (h : u + v + w = 0) (hs : 0 ≤ u * v) :
    |u| + |v| = |w| := by
  have hw : w = -(u + v) := by linarith only [h]
  rw [hw, abs_neg]
  rcases mul_nonneg_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (add_nonneg hu hv)]
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (add_nonpos hu hv)]
    ring

private structure UnitAxis (X a b c : ℤ) : Prop where
  ha : |a| ≤ X
  hb : |b| ≤ X
  hc : |c| ≤ X
  eq : |a| + |b| + |c| = 2 * X
  mx : |a| = X ∨ |b| = X ∨ |c| = X

private theorem UnitAxis.rot {X a b c : ℤ} (h : UnitAxis X a b c) : UnitAxis X b c a := by
  refine ⟨h.hb, h.hc, h.ha, by linarith only [h.eq], ?_⟩
  rcases h.mx with he | he | he
  · exact Or.inr (Or.inr he)
  · exact Or.inl he
  · exact Or.inr (Or.inl he)

private theorem unit_axis {N a b c p q r : ℤ}
    (ha : |a| ≤ N) (hb : |b| ≤ N) (hc : |c| ≤ N)
    (hp : |p| = 1) (hq : |q| = 1) (hr : |r| = 1)
    (hs : p * a + q * b + r * c = 0) : ∃ X, X ≤ N ∧ UnitAxis X a b c := by
  rcases mul_nonneg_of_three (p * a) (q * b) (r * c) with h | h | h
  · have he := unit_absSum hs h
    simp only [abs_mul, hp, hq, hr, one_mul] at he
    refine ⟨|c|, hc, ?_, ?_, le_rfl, ?_, Or.inr (Or.inr rfl)⟩ <;>
      linarith only [he, abs_nonneg a, abs_nonneg b]
  · have he := unit_absSum (w := p * a) (by linarith only [hs]) h
    simp only [abs_mul, hp, hq, hr, one_mul] at he
    refine ⟨|a|, ha, le_rfl, ?_, ?_, ?_, Or.inl rfl⟩ <;>
      linarith only [he, abs_nonneg b, abs_nonneg c]
  · have he := unit_absSum (w := q * b) (by linarith only [hs]) h
    simp only [abs_mul, hp, hq, hr, one_mul] at he
    refine ⟨|b|, hb, ?_, le_rfl, ?_, ?_, Or.inr (Or.inl rfl)⟩ <;>
      linarith only [he, abs_nonneg c, abs_nonneg a]

private theorem unit_positive {u : ℤ} (h : u ≠ 0) : 1 ≤ |u| := by
  have hpos : 0 < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm (abs_ne_zero.mpr h))
  exact Int.add_one_le_of_lt hpos

private theorem unit_factor {u v : ℤ} (h : |u * v| = 1) : |u| ≤ 1 ∧ 1 ≤ |v| := by
  have hv := unit_positive (u := v) (by
    intro h0
    rw [h0, mul_zero, abs_zero] at h
    exact zero_ne_one h)
  rw [abs_mul] at h
  exact ⟨by linarith only [h, mul_le_mul_of_nonneg_left hv (abs_nonneg u)], hv⟩

-- A row with maximal absolute second coordinate is within one of maximal
-- in the first coordinate, by the determinant bound with any other row.
private theorem unit_near {u v y z : ℤ} (hz : 1 ≤ |z|) (hy : |y| ≤ |z|)
    (h : |u * z - y * v| = 1) : |u| ≤ |v| + 1 := by
  have htri := abs_add_le (u * z - y * v) (y * v)
  rw [sub_add_cancel, h, abs_mul, abs_mul] at htri
  by_contra hn
  have ht := lt_of_not_ge hn
  have hd : 0 ≤ |u| - |v| := by linarith only [ht]
  linarith only [ht, htri, mul_le_mul_of_nonneg_left hz hd,
    mul_le_mul_of_nonneg_right hy (abs_nonneg v)]

private theorem unit_reverse {a b d e : ℤ} (h : |a * e - d * b| = 1) :
    |b * d - e * a| = 1 := by
  rw [mul_comm b d, mul_comm e a, abs_sub_comm]
  exact h

-- The three rows are (a,d), (b,e), (c,f). Start with |d| = Y.
private theorem unit_gapAt {X Y a b c d e f : ℤ}
    (hx : UnitAxis X a b c) (hy : UnitAxis Y d e f)
    (hab : |a * e - d * b| = 1) (hbc : |b * f - e * c| = 1) (hca : |c * d - f * a| = 1)
    (hmax : |d| = Y) :
    X - 1 ≤ (X - |a|) * (Y - |d|) + (X - |b|) * (Y - |e|) + (X - |c|) * (Y - |f|) := by
  have hs : |e| + |f| = Y := by linarith only [hy.eq, hmax]
  have he : Y - |e| = |f| := by linarith only [hs]
  have hf : Y - |f| = |e| := by linarith only [hs]
  rw [he, hf, hmax, sub_self, mul_zero, zero_add]
  have hb := sub_nonneg.mpr hx.hb
  have hc := sub_nonneg.mpr hx.hc
  by_cases he0 : e = 0
  · rw [he0, zero_mul, sub_zero] at hbc
    obtain ⟨hb1, hf1⟩ := unit_factor hbc
    linarith only [hb1, mul_le_mul_of_nonneg_left hf1 hb, mul_nonneg hc (abs_nonneg e)]
  by_cases hf0 : f = 0
  · rw [hf0, mul_zero, zero_sub, abs_neg, mul_comm e c] at hbc
    obtain ⟨hc1, he1⟩ := unit_factor hbc
    linarith only [hc1, mul_le_mul_of_nonneg_left he1 hc, mul_nonneg hb (abs_nonneg f)]
  have he1 := unit_positive he0
  have hf1 := unit_positive hf0
  have hd1 : 1 ≤ |d| := by linarith only [he1, hy.hb, hmax]
  have hax : X ≤ |a| + 1 := by
    rcases hx.mx with h | h | h
    · linarith only [h]
    · have hba := unit_near hd1 (by rw [hmax]; exact hy.hb) (unit_reverse hab)
      linarith only [h, hba]
    · have hca' := unit_near hd1 (by rw [hmax]; exact hy.hc) hca
      linarith only [h, hca']
  linarith only [hx.eq, hax, mul_le_mul_of_nonneg_left hf1 hb,
    mul_le_mul_of_nonneg_left he1 hc]

private theorem unit_gap {X Y a b c d e f : ℤ}
    (hx : UnitAxis X a b c) (hy : UnitAxis Y d e f)
    (hab : |a * e - d * b| = 1) (hbc : |b * f - e * c| = 1) (hca : |c * d - f * a| = 1) :
    X - 1 ≤ (X - |a|) * (Y - |d|) + (X - |b|) * (Y - |e|) + (X - |c|) * (Y - |f|) := by
  rcases hy.mx with h | h | h
  · exact unit_gapAt hx hy hab hbc hca h
  · linarith only [unit_gapAt hx.rot hy.rot hbc hca hab h]
  · linarith only [unit_gapAt hx.rot.rot hy.rot.rot hca hab hbc h]

theorem unitBound {N : ℤ} (_hN : 3 ≤ N) (a b c : Vec)
    (ha : Box N a) (hb : Box N b) (hc : Box N c)
    (hp : |det b c| = 1) (hq : |det c a| = 1) (hr : |det a b| = 1) :
    W N a + W N b + W N c ≤ 2 * (N ^ 2 - N + 1) := by
  obtain ⟨X, hX, hx⟩ := unit_axis ha.1 hb.1 hc.1 hp hq hr (by unfold det; ring)
  obtain ⟨Y, hY, hy⟩ := unit_axis ha.2 hb.2 hc.2 hp hq hr (by unfold det; ring)
  unfold det at hp hq hr
  have hxgap := unit_gap hx hy hr hp hq
  have hygap := unit_gap hy hx
    (by rw [abs_sub_comm]; exact hr)
    (by rw [abs_sub_comm]; exact hp)
    (by rw [abs_sub_comm]; exact hq)
  have hgap : N - 1 ≤ (N - X) * (N - Y) +
      ((X - |a.x|) * (Y - |a.y|) + (X - |b.x|) * (Y - |b.y|) + (X - |c.x|) * (Y - |c.y|)) := by
    rcases hY.eq_or_lt with he | hlt
    · rw [he, sub_self, mul_zero, zero_add]
      rw [he] at hygap
      linarith only [hygap]
    · have hd : 1 ≤ N - Y := by linarith only [Int.add_one_le_of_lt hlt]
      linarith only [hxgap, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hX)]
  unfold W
  linarith only [hgap, congrArg (fun z : ℤ => N * z) hx.eq,
    congrArg (fun z : ℤ => N * z) hy.eq, congrArg (fun z : ℤ => Y * z) hx.eq,
    congrArg (fun z : ℤ => X * z) hy.eq]

/- Centered widths and the dependence among the normals. -/
/-- Weighted width sum for three normals. -/
def S (N : ℤ) (a b c : Vec) :=
  |det b c| * W N a + |det c a| * W N b + |det a b| * W N c

theorem wpos {N : ℤ} (a : Vec) (ha : Box N a) : 0 ≤ W N a := by
  unfold W
  linarith only [mul_nonneg (abs_nonneg a.x) (sub_nonneg.mpr ha.2),
                 mul_nonneg (abs_nonneg a.y) (sub_nonneg.mpr ha.1)]

theorem wsum {N : ℤ} (a : Vec) (ha : Box N a) :
    W N a + N * (|a.x| + |a.y|) ≤ 2 * N ^ 2 := by
  unfold W
  linarith only [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]

theorem wprod {N : ℤ} (hN : 3 ≤ N) (a : Vec) (ga : Reg a) :
    W N a ≤ N + (N - 2) * (|a.x| * |a.y|) := by
  have hh : |a.x| + |a.y| ≤ 1 + |a.x| * |a.y| := by
    by_cases hx : a.x = 0
    · simpa [hx] using ga.1 hx
    by_cases hy : a.y = 0
    · simpa [hy] using ga.2 hy
    have hx1 : 1 ≤ |a.x| := by have := abs_pos.mpr hx; omega
    have hy1 : 1 ≤ |a.y| := by have := abs_pos.mpr hy; omega
    linarith only [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
  unfold W
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ N by omega)]

theorem absThree (a b c : ℤ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le a b) le_rfl
    _ = |a| + |b| + |c| := by ring

theorem relation (p q r x y z : ℤ) (h : p * x + q * y + r * z = 0) :
    |r| * |z| ≤ |p| * |x| + |q| * |y| := by
  rw [← abs_mul, show r * z = -(p * x + q * y) by linarith only [h], abs_neg,
      ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem coarse {N : ℤ} (hN : 3 ≤ N) (a b c : Vec) (ha : Box N a) (hb : Box N b) :
    S N a b c + 2 * |det a b| * (|c.x| * |c.y|) ≤
      2 * (|det b c| + |det c a|) * N ^ 2 := by
  have hx := relation (det b c) (det c a) (det a b) a.x b.x c.x (by unfold det; ring)
  have hy := relation (det b c) (det c a) (det a b) a.y b.y c.y (by unfold det; ring)
  have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) (show 0 ≤ N by omega)
  have h1 := mul_le_mul_of_nonneg_left (wsum a ha) (abs_nonneg (det b c))
  have h2 := mul_le_mul_of_nonneg_left (wsum b hb) (abs_nonneg (det c a))
  unfold S
  rw [show W N c = N * (|c.x| + |c.y|) - 2 * |c.x| * |c.y| from rfl]
  linarith only [h,h1,h2]

theorem wtotal {N : ℤ} (hN : 3 ≤ N) (a b c : Vec)
    (ha : Box N a) (hb : Box N b) (ga : Reg a) (gb : Reg b) (gc : Reg c) :
    S N a b c ≤ (|det b c| + |det c a|) * (N ^ 2 - N) +
      |det a b| * (N + (N - 2) * (|c.x| * |c.y|)) := by
  unfold S
  linarith only [mul_le_mul_of_nonneg_left (width_le hN a ha ga) (abs_nonneg (det b c)),
    mul_le_mul_of_nonneg_left (width_le hN b hb gb) (abs_nonneg (det c a)),
    mul_le_mul_of_nonneg_left (wprod hN c gc) (abs_nonneg (det a b))]

theorem blend {N x r z t : ℤ} (hN : 3 ≤ N)
    (co : t + 2 * r * z ≤ 2 * x * N ^ 2)
    (wt : t ≤ x * (N ^ 2 - N) + r * (N + (N - 2) * z)) :
    t ≤ 2 * x * (N ^ 2 - N - 1) + 2 * r := by
  by_contra! bad
  linarith only [mul_le_mul_of_nonneg_left co (show 0 ≤ N - 2 by omega), wt,
    mul_lt_mul_of_pos_left bad (show 0 < N by omega)]

theorem center_id (N : ℤ) (a b c : Line) :
    2 * triple a b c = centered N a * det b.v c.v +
      centered N b * det c.v a.v + centered N c * det a.v b.v := by
  unfold centered triple det
  ring

theorem center_bound (N : ℤ) (a b c : Line)
    (ha : |centered N a| ≤ W N a.v) (hb : |centered N b| ≤ W N b.v)
    (hc : |centered N c| ≤ W N c.v) :
    |2 * triple a b c| ≤ S N a.v b.v c.v := by
  rw [center_id N a b c]
  refine (absThree _ _ _).trans ?_
  simp only [abs_mul, S]
  linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg (det b.v c.v)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (det c.v a.v)),
    mul_le_mul_of_nonneg_left hc (abs_nonneg (det a.v b.v))]

/- Integer estimates. We work with 5 times the width, so no rounding occurs. -/

theorem sideFacts {N : ℤ} (hN : 3 ≤ N) :
    5 ≤ L N ∧ 5 * (N ^ 2 - N) ≤ 6 * L N ∧ 5 * N ^ 2 ≤ 9 * L N ∧
    10 * (N ^ 2 - N + 1) ≤ 14 * L N := by
  unfold L
  have h : 0 ≤ (N - 3) * (N - 4) := by
    by_cases hn : N = 3
    · rw [hn]; norm_num
    exact mul_nonneg (by omega) (by omega)
  have hs := sq_nonneg (N - 3)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem scaleSq {t k l w : ℤ} (ht : 0 ≤ t) (h : 5 * t ≤ k * l) (hk : k ^ 2 ≤ 200 * w) :
    t ^ 2 ≤ 8 * w * l ^ 2 := by
  have hn : 0 ≤ 5 * t := by omega
  have hm := mul_le_mul h h hn (hn.trans h)
  linarith only [hm,mul_le_mul_of_nonneg_right hk (sq_nonneg l)]

theorem smallRatio {p q r : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hx : 4 ≤ p + q) (hr : r ≤ p + q) :
    (6 * (p + q + r)) ^ 2 ≤ 200 * (p * q * r) := by
  let x := p + q
  have rx : r ≤ x := hr
  have x0 : 0 ≤ x := by unfold x; omega
  have r0 : 0 ≤ r := by omega
  have xr : x ≤ 2 * r := by unfold x; omega
  change (6 * (x + r)) ^ 2 ≤ _
  by_cases ep : p = 1
  · have h1 : 3 * x ≤ 4 * r := by unfold x; omega
    have h2 : 3 * x ≤ 4 * (p * q) := by unfold x; rw [ep]; omega
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr rx),
      mul_le_mul_of_nonneg_right h2 r0,
      mul_nonneg r0 (sub_nonneg.mpr xr)]
  · have hy : x ≤ p * q := by
      unfold x
      linarith only [mul_nonneg (show 0 ≤ p - 2 by omega) (show 0 ≤ q - 2 by omega),
        show 4 ≤ p + q from hx]
    linarith only [mul_le_mul_of_nonneg_left xr x0, mul_le_mul_of_nonneg_right rx r0,
      mul_le_mul_of_nonneg_right hy r0, mul_nonneg x0 r0]

theorem middleRatio {p q r : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hr : 4 ≤ r) (hx : p + q ≤ r) (hup : r ≤ 4 * (p + q)) :
    (10 * (p + q) + 2 * r) ^ 2 ≤ 200 * (p * q * r) := by
  by_cases h : 4 ≤ p + q
  · have h1 : 3 * (p + q) ≤ 4 * (p * q) := by
      by_cases ep : p = 1
      · rw [ep]; omega
      linarith only [mul_nonneg (show 0 ≤ p - 2 by omega) (show 0 ≤ q - 2 by omega), h]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hup),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ r by omega),
      mul_nonneg (show 0 ≤ p + q by omega) (sub_nonneg.mpr hx), sq_nonneg (p + q)]
  · have ep : p = 1 := by omega
    have eq : q = 1 ∨ q = 2 := by omega
    subst p
    rcases eq with eq | eq <;> subst q <;> norm_num at hup <;> interval_cases r <;> norm_num

/-- The three elementary estimates suffice for all largest minors r ≥ 4. -/
theorem bigMinor {N p q r t : ℤ} (hN : 3 ≤ N)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : 4 ≤ r)
    (ht : 0 ≤ t) (hw : t ≤ (p + q + r) * (N ^ 2 - N))
    (hco : t ≤ 2 * (p + q) * N ^ 2) (hblend : t ≤ 2 * (p + q) * (N ^ 2 - N - 1) + 2 * r) :
    t ^ 2 ≤ 8 * (p * q * r) * (L N) ^ 2 := by
  obtain ⟨h5,hm,hn,_⟩ := sideFacts hN
  have hx : 0 ≤ p + q := by omega
  by_cases lo : r ≤ p + q
  · apply scaleSq (k := 6 * (p + q + r)) ht
    · linarith only [hw, mul_le_mul_of_nonneg_left hm (show 0 ≤ p + q + r by omega)]
    · exact smallRatio hp hpq hqr (by omega) lo
  by_cases mid : r ≤ 4 * (p + q)
  · apply scaleSq (k := 10 * (p + q) + 2 * r) ht
    · linarith only [hblend, mul_le_mul_of_nonneg_left hm hx,
        mul_nonneg (show 0 ≤ r - (p + q) by omega) (sub_nonneg.mpr h5)]
    · exact middleRatio hp hpq hr (by omega) mid
  · apply scaleSq (k := 18 * (p + q)) ht
    · linarith only [hco,mul_le_mul_of_nonneg_left hn hx]
    have hy : p + q ≤ 2 * (p * q) := by
      linarith only [mul_nonneg (show 0 ≤ p - 1 by omega) (show 0 ≤ q - 1 by omega),
        show 2 ≤ p + q by omega]
    linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ r by omega),
      mul_nonneg (show 0 ≤ r - 4 * (p + q) by omega) hx, sq_nonneg (p + q)]

theorem lastThree {N z t : ℤ} (hN : 3 ≤ N) (ht : 0 ≤ t)
    (hc : t + 2 * 3 * z ≤ 2 * (1 + 1) * N ^ 2)
    (hw : t ≤ (1 + 1) * (N ^ 2 - N) + 3 * (N + (N - 2) * z)) :
    t ^ 2 ≤ 8 * (1 * 1 * 3) * (L N) ^ 2 := by
  by_cases large : 5 ≤ N
  · have h := blend hN hc hw
    have upper : 17 * t ≤ 82 * L N := by
      unfold L
      linarith only [large,h,sq_nonneg (N - 5)]
    have non : 0 ≤ 17 * t := by omega
    linarith only [mul_le_mul upper upper non (non.trans upper), sq_nonneg (L N)]
  · have small : N = 3 ∨ N = 4 := by omega
    rcases small with rfl|rfl
    · norm_num at hc hw
      have h : t ≤ 24 := by omega
      norm_num [L]
      nlinarith
    · norm_num at hc hw
      have h : t ≤ 48 := by omega
      norm_num [L]
      nlinarith

/- Assemble the sorted minor estimates and remove the ordering assumption. -/
theorem sortedBound {N p q r : ℤ} (hN : 3 ≤ N) (a b c : Vec)
    (ha : Box N a) (hb : Box N b) (hc : Box N c)
    (ga : Reg a) (gb : Reg b) (gc : Reg c)
    (ep : |det b c| = p) (eq : |det c a| = q) (er : |det a b| = r)
    (hp : 1 ≤ p) (pq : p ≤ q) (qr : q ≤ r) :
    (S N a b c) ^ 2 ≤ 8 * (p * q * r) * (L N) ^ 2 := by
  have wa := width_le hN a ha ga
  have wb := width_le hN b hb gb
  have wc := width_le hN c hc gc
  have hS : S N a b c = p * W N a + q * W N b + r * W N c := by rw [S,ep,eq,er]
  have p0 : 0 ≤ p := by omega
  have q0 : 0 ≤ q := by omega
  have r0 : 0 ≤ r := by omega
  have st : 0 ≤ S N a b c := by
    rw [hS]
    exact add_nonneg (add_nonneg (mul_nonneg p0 (wpos a ha)) (mul_nonneg q0 (wpos b hb)))
      (mul_nonneg r0 (wpos c hc))
  have allw : S N a b c ≤ (p + q + r) * (N ^ 2 - N) := by
    rw [hS]
    linarith only [mul_le_mul_of_nonneg_left wa p0, mul_le_mul_of_nonneg_left wb q0,
      mul_le_mul_of_nonneg_left wc r0]
  have co := coarse hN a b c ha hb
  have wt := wtotal hN a b c ha hb ga gb gc
  rw [ep,eq,er] at co wt
  by_cases hi : 4 ≤ r
  · apply bigMinor hN hp pq qr hi st allw _ (blend hN co wt)
    linarith only [co,mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 2 by decide) r0)
      (mul_nonneg (abs_nonneg c.x) (abs_nonneg c.y))]
  obtain ⟨h5,hm,_,hu⟩ := sideFacts hN
  by_cases sum : 4 ≤ p + q
  · apply scaleSq (k := 6 * (p + q + r)) st
    · linarith only [allw, mul_le_mul_of_nonneg_left hm (show 0 ≤ p + q + r by omega)]
    exact smallRatio hp pq qr sum (by omega)
  have : p = 1 := by omega
  subst this
  have qs : q = 1 ∨ q = 2 := by omega
  rcases qs with hq|hq <;> subst hq
  · have rs : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases rs with hr|hr|hr <;> subst hr
    · apply scaleSq (k := 14) st
      · linarith only [hS,hu,unitBound hN a b c ha hb hc ep eq er]
      norm_num
    · apply scaleSq (k := 20) st
      · linarith only [hS,apBound hN a b c ha hb hc ep eq er]
      norm_num
    · exact lastThree hN st co wt
  · have ab := highBound hN a b ha hb ga gb (by omega) (by omega)
    have bc := highBound hN b c hb hc gb gc (by omega) (by omega)
    have ca := highBound hN c a hc ha gc ga (by omega) (by omega)
    have rs : r = 2 ∨ r = 3 := by omega
    rcases rs with hr|hr <;> subst hr
    · apply scaleSq (k := 27) st
      · omega
      norm_num
    · apply scaleSq (k := 33) st
      · omega
      norm_num

/-- The determinant-normalized width bound. -/
def Good (N : ℤ) (a b c : Vec) : Prop :=
  (S N a b c) ^ 2 ≤ 8 * (|det b c| * |det c a| * |det a b|) * (L N) ^ 2

theorem rot {N : ℤ} {a b c : Vec} (h : Good N b c a) : Good N a b c := by
  unfold Good S at h ⊢
  simpa only [add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using h

theorem swapAB {N : ℤ} {a b c : Vec} (h : Good N b a c) : Good N a b c := by
  unfold Good S at h ⊢
  rw [detFlip a c,detFlip c b,detFlip b a] at h
  simpa only [add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using h

theorem width_bound {N : ℤ} (hN : 3 ≤ N) (a b c : Vec)
    (ha : Box N a) (hb : Box N b) (hc : Box N c)
    (ga : Reg a) (gb : Reg b) (gc : Reg c)
    (hp : 1 ≤ |det b c|) (hq : 1 ≤ |det c a|) (hr : 1 ≤ |det a b|) :
    Good N a b c := by
  have go : ∀ i j k : Vec, Box N i → Box N j → Box N k → Reg i → Reg j → Reg k →
      1 ≤ |det j k| → |det j k| ≤ |det k i| → |det k i| ≤ |det i j| → Good N i j k :=
    fun i j k hi hj hk gi gj gk => sortedBound hN i j k hi hj hk gi gj gk rfl rfl rfl
  have f1 := detFlip c b
  have f2 := detFlip a c
  have f3 := detFlip b a
  by_cases pq : |det b c| ≤ |det c a|
  · by_cases qr : |det c a| ≤ |det a b|
    · exact go a b c ha hb hc ga gb gc hp pq qr
    by_cases pr : |det b c| ≤ |det a b|
    · exact swapAB (rot (go a c b ha hc hb ga gc gb (by omega) (by omega) (by omega)))
    · exact rot (rot (go c a b hc ha hb gc ga gb hr (by omega) pq))
  · by_cases pr : |det b c| ≤ |det a b|
    · exact swapAB (go b a c hb ha hc gb ga gc (by omega) (by omega) (by omega))
    by_cases qr : |det c a| ≤ |det a b|
    · exact rot (go b c a hb hc ha gb gc ga hq qr (by omega))
    · exact rot (swapAB (go c b a hc hb ha gc gb ga (by omega) (by omega) (by omega))
      : Good N b c a)

/-- Integer points of the (N + 1) by (N + 1) grid. -/
def OnGrid (N : ℤ) (p : Vec) : Prop :=
  0 ≤ p.x ∧ p.x ≤ N ∧ 0 ≤ p.y ∧ p.y ≤ N

/-- Use unit normals for vertical and horizontal lines. Other normals
come directly from the difference of the endpoints. -/
def through (p q : Vec) : Line :=
  if p.x = q.x then ⟨⟨1, 0⟩, p.x⟩
  else if p.y = q.y then ⟨⟨0, 1⟩, p.y⟩
  else ⟨⟨q.y - p.y, p.x - q.x⟩, (q.y - p.y) * p.x + (p.x - q.x) * p.y⟩

theorem through_incidence (p q : Vec) :
    (through p q).v.x * p.x + (through p q).v.y * p.y = (through p q).t ∧
    (through p q).v.x * q.x + (through p q).v.y * q.y = (through p q).t := by
  by_cases hx : p.x = q.x
  · simp [through, hx]
  by_cases hy : p.y = q.y
  · simp [through, hx, hy]
  rw [through, ite_eq_right hx, ite_eq_right hy]
  exact ⟨rfl, by dsimp; ring⟩

theorem through_nonzero (p q : Vec) :
    (through p q).v.x ≠ 0 ∨ (through p q).v.y ≠ 0 := by
  by_cases hx : p.x = q.x
  · simp [through, hx]
  by_cases hy : p.y = q.y
  · simp [through, hx, hy]
  rw [through, ite_eq_right hx, ite_eq_right hy]
  exact Or.inr (sub_ne_zero.mpr hx)

private theorem endpointSpan {N x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ N)
    (hy : 0 ≤ y) (hy' : y ≤ N) :
    |x + y - N| ≤ N - |x - y| := by
  apply abs_le.mpr
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega

/-- Each coordinate's midpoint can approach the boundary only to within
half of the corresponding displacement. Bound the two contributions separately. -/
theorem endpoints {N : ℤ} (hN : 3 ≤ N) {p q : Vec}
    (hp : OnGrid N p) (hq : OnGrid N q) :
    Box N (through p q).v ∧ Reg (through p q).v ∧
      |centered N (through p q)| ≤ W N (through p q).v := by
  obtain ⟨px, px', py, py'⟩ := hp
  obtain ⟨qx, qx', qy, qy'⟩ := hq
  by_cases hx : p.x = q.x
  · rw [through, ite_eq_left hx]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Box, abs_one, abs_zero]
      omega
    · simp [Reg]
    · simp only [centered, W, abs_one, abs_zero, add_zero, mul_zero, sub_zero]
      exact abs_le.mpr (by omega)
  by_cases hy : p.y = q.y
  · rw [through, ite_eq_right hx, ite_eq_left hy]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Box, abs_one, abs_zero]
      omega
    · simp [Reg]
    · simp only [centered, W, abs_one, abs_zero, zero_add, mul_zero, zero_mul, sub_zero]
      exact abs_le.mpr (by omega)
  rw [through, ite_eq_right hx, ite_eq_right hy]
  refine ⟨?_, ?_, ?_⟩
  · change |q.y - p.y| ≤ N ∧ |p.x - q.x| ≤ N
    exact ⟨abs_le.mpr (by omega), abs_le.mpr (by omega)⟩
  · exact ⟨fun h => False.elim (hy (sub_eq_zero.mp h).symm),
      fun h => False.elim (hx (sub_eq_zero.mp h))⟩
  dsimp only [centered, W]
  rw [show 2 * ((q.y - p.y) * p.x + (p.x - q.x) * p.y) - N * ((q.y - p.y) + (p.x - q.x)) =
    (q.y - p.y) * (p.x + q.x - N) + (p.x - q.x) * (q.y + p.y - N) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (endpointSpan px px' qx qx') (abs_nonneg (q.y - p.y)),
    mul_le_mul_of_nonneg_left (endpointSpan qy qy' py py') (abs_nonneg (p.x - q.x))]

/-- A rational intersection point. -/
structure QPoint where
  /-- Horizontal coordinate. -/
  x : ℚ
  /-- Vertical coordinate. -/
  y : ℚ

/-- Incidence of a rational point with a line. -/
def incident (a : Line) (p : QPoint) : Prop :=
  (a.v.x : ℚ) * p.x + (a.v.y : ℚ) * p.y = (a.t : ℚ)

/-- Cramer numerators for two intersecting lines. -/
def cramer (a b : Line) : Vec :=
  ⟨a.t * b.v.y - a.v.y * b.t, a.v.x * b.t - a.t * b.v.x⟩

/-- The intersection of two lines. -/
def intersection (a b : Line) : QPoint :=
  ⟨((cramer a b).x : ℚ) / (det a.v b.v : ℚ),
   ((cramer a b).y : ℚ) / (det a.v b.v : ℚ)⟩

theorem intersection_incident (a b : Line) (h : det a.v b.v ≠ 0) :
    incident a (intersection a b) ∧ incident b (intersection a b) := by
  have hd : (det a.v b.v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  constructor <;> simp only [incident, intersection] <;> field_simp <;>
    simp only [cramer, det, Int.cast_sub, Int.cast_mul] <;> ring

theorem intersection_unique (a b : Line) (h : det a.v b.v ≠ 0) (p : QPoint)
    (ha : incident a p) (hb : incident b p) : p = intersection a b := by
  have hd : (det a.v b.v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  unfold incident at ha hb
  have hx : p.x = ((cramer a b).x : ℚ) / (det a.v b.v : ℚ) := by
    apply (eq_div_iff hd).mpr
    simp only [cramer, det, Int.cast_sub, Int.cast_mul]
    rw [← ha, ← hb]
    ring
  have hy : p.y = ((cramer a b).y : ℚ) / (det a.v b.v : ℚ) := by
    apply (eq_div_iff hd).mpr
    simp only [cramer, det, Int.cast_sub, Int.cast_mul]
    rw [← ha, ← hb]
    ring
  change QPoint.mk p.x p.y = intersection a b
  rw [hx, hy]
  rfl

/-- The rational cross product. -/
def crossQ (p q : QPoint) : ℚ := p.x * q.y - p.y * q.x

-- Each term is a consecutive pair in the shoelace sum around the triangle.
/-- The signed shoelace sum of three intersections. -/
def shoelace (a b c : Line) : ℚ :=
  crossQ (intersection b c) (intersection c a) +
  crossQ (intersection c a) (intersection a b) +
  crossQ (intersection a b) (intersection b c)

/-- The triangle area. -/
def area (a b c : Line) : ℚ := |shoelace a b c| / 2

private theorem cramer_cross (a b c : Line) :
    det (cramer b c) (cramer c a) = c.t * triple a b c := by
  simp only [cramer, triple, det]
  ring

private theorem intersection_cross (a b c : Line) :
    crossQ (intersection b c) (intersection c a) =
      (c.t : ℚ) * (triple a b c : ℚ) / ((det b.v c.v : ℚ) * (det c.v a.v : ℚ)) := by
  simp only [crossQ, intersection, div_mul_div_comm, ← sub_div]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (cramer_cross a b c)
  change (↑((cramer b c).x * (cramer c a).y - (cramer b c).y * (cramer c a).x) : ℚ) =
    (↑(c.t * triple a b c) : ℚ) at h
  simp only [Int.cast_sub, Int.cast_mul] at h
  rw [h]

private theorem shoelace_algebra {p q r x y z t : ℚ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (ht : t = x * p + y * q + z * r) :
    (z * t/(p * q) + x * t/(q * r) + y * t/(r * p)) * (p * q * r) = t ^ 2 := by
  calc
    _ = (x * p + y * q + z * r) * t := by field_simp; ring
    _ = t ^ 2 := by rw [← ht, pow_two]

theorem shoelace_eq (a b c : Line) (h : Transversal a b c) :
    shoelace a b c * ((det b.v c.v : ℚ) * (det c.v a.v : ℚ) * (det a.v b.v : ℚ)) =
      (triple a b c : ℚ) ^ 2 := by
  have h₁ : triple b c a = triple a b c := by unfold triple; ring
  have h₂ : triple c a b = triple a b c := by unfold triple; ring
  simp only [shoelace, intersection_cross, h₁, h₂]
  apply shoelace_algebra (Int.cast_ne_zero.mpr h.1) (Int.cast_ne_zero.mpr h.2.1)
    (Int.cast_ne_zero.mpr h.2.2)
  simp only [triple, Int.cast_add, Int.cast_mul]

private theorem geo_absMul (u v : ℚ) : |u * v| = |u| * |v| := by
  apply (abs_eq (mul_nonneg (abs_nonneg u) (abs_nonneg v))).mpr
  rcases abs_choice u with hu | hu <;> rcases abs_choice v with hv | hv
  · exact Or.inl (by rw [hu, hv])
  · exact Or.inr (by rw [hu, hv, mul_neg, neg_neg])
  · exact Or.inr (by rw [hu, hv, neg_mul, neg_neg])
  · exact Or.inl (by rw [hu, hv, neg_mul, mul_neg, neg_neg])

theorem area_eq (a b c : Line) (h : Valid a b c) :
    area a b c = ((triple a b c : ℚ) ^ 2) /
      (2 * (↑|det b.v c.v| : ℚ) * (↑|det c.v a.v| : ℚ) * (↑|det a.v b.v| : ℚ)) := by
  have hp : |(det b.v c.v : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr h.1)
  have hq : |(det c.v a.v : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr h.2.1)
  have hr : |(det a.v b.v : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr h.2.2.1)
  have hs := congrArg (fun z : ℚ => |z|) (shoelace_eq a b c ⟨h.1,h.2.1,h.2.2.1⟩)
  simp only [geo_absMul, abs_of_nonneg (sq_nonneg (triple a b c : ℚ))] at hs
  simp only [area, Int.cast_abs]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0)
    hp) hq) hr)).mpr
  rw [← hs]
  ring

/-- The determinant test is equivalent to nonparallel sides and positive area. -/
theorem valid_iff (a b c : Line) :
    Valid a b c ↔ Transversal a b c ∧ 0 < area a b c := by
  constructor
  · intro h
    refine ⟨⟨h.1,h.2.1,h.2.2.1⟩,?_⟩
    rw [area_eq a b c h]
    have pp (v : ℤ) (hv : v ≠ 0) : (0:ℚ) < ↑|v| := by exact_mod_cast abs_pos.mpr hv
    have ht : (triple a b c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h.2.2.2
    exact div_pos (sq_pos_of_ne_zero ht)
      (mul_pos (mul_pos (mul_pos (by norm_num) (pp _ h.1)) (pp _ h.2.1)) (pp _ h.2.2.1))
  · rintro ⟨h,ha⟩
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    intro ht
    have he := shoelace_eq a b c h
    rw [ht,Int.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    have hn := mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr h.1 : (det b.v c.v : ℚ) ≠ 0)
      (Int.cast_ne_zero.mpr h.2.1)) (Int.cast_ne_zero.mpr h.2.2)
    have hs := (mul_eq_zero.mp he).resolve_right hn
    simp [area,hs] at ha

/- From directions to the original extremal problem. -/

/-- This line is specified by two distinct points of the grid. -/
def GridLine (N : ℤ) (a : Line) : Prop :=
  ∃ p q : Vec, OnGrid N p ∧ OnGrid N q ∧ p ≠ q ∧ a = through p q

theorem controls {N : ℤ} (hN : 3 ≤ N) {a : Line} (h : GridLine N a) :
    Box N a.v ∧ Reg a.v ∧ |centered N a| ≤ W N a.v := by
  obtain ⟨_,_,hp,hq,_,rfl⟩ := h
  exact endpoints hN hp hq

/-- Cleared integer inequality for any admissible triple. -/
theorem determinant_bound {N : ℤ} (hN : 3 ≤ N) {a b c : Line}
    (ha : GridLine N a) (hb : GridLine N b) (hc : GridLine N c) (h : Valid a b c) :
    (triple a b c) ^ 2 ≤ 2 * |det b.v c.v| * |det c.v a.v| * |det a.v b.v| * (L N) ^ 2 := by
  obtain ⟨ba,ga,ea⟩ := controls hN ha
  obtain ⟨bb,gb,eb⟩ := controls hN hb
  obtain ⟨bc,gc,ec⟩ := controls hN hc
  have pos (t : ℤ) (ne : t ≠ 0) : 1 ≤ |t| := by have := abs_pos.mpr ne; omega
  have bd := width_bound hN a.v b.v c.v ba bb bc ga gb gc
    (pos _ h.1) (pos _ h.2.1) (pos _ h.2.2.1)
  unfold Good at bd
  have h1 := center_bound N a b c ea eb ec
  have h2 := abs_nonneg (2 * triple a b c)
  have h3 := mul_le_mul h1 h1 h2 (h2.trans h1)
  rcases abs_choice (2 * triple a b c) with he|he <;>
    rw [he] at h3 <;> linarith only [bd,h3]

theorem upper {N : ℤ} (hN : 3 ≤ N) {a b c : Line} (ha : GridLine N a)
    (hb : GridLine N b) (hc : GridLine N c) (h : Valid a b c) :
    area a b c ≤ (L N : ℚ) ^ 2 := by
  have pos (z : ℤ) (nz : z ≠ 0) : 0 < (↑|z| : ℚ) := by
    exact_mod_cast (abs_pos.mpr nz)
  have hp := pos _ h.1
  have hq := pos _ h.2.1
  have hr := pos _ h.2.2.1
  rw [area_eq a b c h]
  apply (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ) < 2) hp) hq) hr)).mpr
  rw [mul_comm ((L N : ℚ) ^ 2)]
  exact_mod_cast determinant_bound hN ha hb hc h

/-- The left extremal line. -/
def leftLine (N : ℤ) : Line := ⟨⟨N - 2,-1⟩,-2⟩
/-- The middle extremal line. -/
def middleLine (N : ℤ) : Line := ⟨⟨N - 1,-1⟩,(N - 1) ^ 2⟩
/-- The right extremal line. -/
def rightLine (N : ℤ) : Line := ⟨⟨N,-1⟩,0⟩

theorem attain {N : ℤ} (hN : 3 ≤ N) :
    GridLine N (leftLine N) ∧ GridLine N (middleLine N) ∧ GridLine N (rightLine N) ∧
    Valid (leftLine N) (middleLine N) (rightLine N) ∧
    area (leftLine N) (middleLine N) (rightLine N) = (L N : ℚ) ^ 2 := by
  have lp : 0 < L N := Lpos N
  have hp : det (middleLine N).v (rightLine N).v = 1 := by
    simp only [det,middleLine,rightLine]; ring
  have hq : det (rightLine N).v (leftLine N).v = -2 := by
    simp only [det,rightLine,leftLine]; ring
  have hr : det (leftLine N).v (middleLine N).v = 1 := by
    simp only [det,leftLine,middleLine]; ring
  have ht : triple (leftLine N) (middleLine N) (rightLine N) = -2 * L N := by
    rw [triple,hp,hq,hr]
    simp only [leftLine,middleLine,rightLine,L]; ring
  have hv : Valid (leftLine N) (middleLine N) (rightLine N) := by
    rw [Valid,hp,hq,hr,ht]
    omega
  refine ⟨?_,?_,?_,hv,?_⟩
  · refine ⟨⟨0,2⟩,⟨1,N⟩,?_,?_,?_,?_⟩
    · simp only [OnGrid]; omega
    · simp only [OnGrid]; omega
    · intro e
      have h := congrArg Vec.x e
      norm_num at h
    · simp [through,leftLine,show (2:ℤ) ≠ N by omega]
  · refine ⟨⟨N - 1,0⟩,⟨N,N - 1⟩,?_,?_,?_,?_⟩
    · simp only [OnGrid]; omega
    · simp only [OnGrid]; omega
    · intro e
      have h : N - 1 = N := congrArg Vec.x e
      omega
    · simp [through,middleLine,show N - 1 ≠ N by omega,show (0:ℤ) ≠ N - 1 by omega]
      ring
  · refine ⟨⟨0,0⟩,⟨1,N⟩,?_,?_,?_,?_⟩
    · simp only [OnGrid]; omega
    · simp only [OnGrid]; omega
    · intro e
      have h := congrArg Vec.x e
      norm_num at h
    · simp [through,rightLine,show (0:ℤ) ≠ N by omega]
  · rw [area_eq _ _ _ hv,ht,hp,hq,hr]
    norm_num
    ring

/-- Rational areas of all nondegenerate triangles cut out by three grid lines. -/
def areas (n : ℕ) : Set ℚ :=
  {s | ∃ a b c : Line, GridLine ((n:ℤ) - 1) a ∧ GridLine ((n:ℤ) - 1) b ∧
        GridLine ((n:ℤ) - 1) c ∧ (Transversal a b c ∧ 0 < area a b c) ∧ area a b c = s}

/-- The maximum - area question in Giovanni Resta's OEIS A234566.
Here n counts grid points per side. Intersections may lie outside the grid. -/
theorem resta_maximum (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest (areas n) ((((n : ℚ) - 2) ^ 2 + 1) ^ 2) := by
  let N : ℤ := (n:ℤ) - 1
  have hN : 3 ≤ N := by unfold N; omega
  have he : (L N : ℚ) = ((n : ℚ) - 2) ^ 2 + 1 := by
    unfold L N
    push_cast
    ring
  rw [← he]
  constructor
  · obtain ⟨a,b,c,hv,heq⟩ := attain hN
    exact ⟨leftLine N,middleLine N,rightLine N,a,b,c,(valid_iff _ _ _).mp hv,heq⟩
  · rintro s ⟨a,b,c,ha,hb,hc,h,rfl⟩
    exact upper hN ha hb hc ((valid_iff _ _ _).mpr h)

end Grid

end
