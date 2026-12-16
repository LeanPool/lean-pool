/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Interval
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Rows

(section `RowS` of the figure-eight soundness proof)
-/

@[expose] public section


open Set

namespace Fig8C

/-! ### rows of interval matrices acting on a parameter difference `w` -/

/-- The real number lies in the interval image of `w` under the row. -/
def Row.mem (x : ℝ) (R : Row) (w : Fin 4 → ℝ) : Prop :=
  ∃ m0 m1 m2 m3 : ℝ, IV.mem m0 R.c0 ∧ IV.mem m1 R.c1 ∧ IV.mem m2 R.c2 ∧ IV.mem m3 R.c3 ∧
    x = m0 * w 0 + m1 * w 1 + m2 * w 2 + m3 * w 3

section
variable {w : Fin 4 → ℝ}

lemma Row.add_mem {x y : ℝ} {a b : Row} (hx : Row.mem x a w) (hy : Row.mem y b w) :
    Row.mem (x + y) (a.add b) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  obtain ⟨n0, n1, n2, n3, k0, k1, k2, k3, rfl⟩ := hy
  exact ⟨m0 + n0, m1 + n1, m2 + n2, m3 + n3, IV.add_mem h0 k0, IV.add_mem h1 k1, IV.add_mem h2 k2,
    IV.add_mem h3 k3, by ring⟩

lemma Row.sub_mem {x y : ℝ} {a b : Row} (hx : Row.mem x a w) (hy : Row.mem y b w) :
    Row.mem (x - y) (a.sub b) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  obtain ⟨n0, n1, n2, n3, k0, k1, k2, k3, rfl⟩ := hy
  exact ⟨m0 - n0, m1 - n1, m2 - n2, m3 - n3, IV.sub_mem h0 k0, IV.sub_mem h1 k1, IV.sub_mem h2 k2,
    IV.sub_mem h3 k3, by ring⟩

lemma Row.neg_mem {x : ℝ} {a : Row} (hx : Row.mem x a w) : Row.mem (-x) a.neg w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  exact ⟨-m0, -m1, -m2, -m3, IV.neg_mem h0, IV.neg_mem h1, IV.neg_mem h2, IV.neg_mem h3, by ring⟩

lemma Row.smul_mem {c x : ℝ} {C : IV} {a : Row} (hc : IV.mem c C) (hx : Row.mem x a w) :
    Row.mem (c * x) (a.smul C) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  exact ⟨c * m0, c * m1, c * m2, c * m3, IV.mul_mem hc h0, IV.mul_mem hc h1, IV.mul_mem hc h2,
    IV.mul_mem hc h3, by ring⟩

/-- real lower / upper bounds of `a * w` -/
noncomputable def lb (a : IV) (v : ℝ) : ℝ := min (toR a.lo * v) (toR a.hi * v)
/-- The larger endpoint of `a · v`. -/
noncomputable def ub (a : IV) (v : ℝ) : ℝ := max (toR a.lo * v) (toR a.hi * v)
/-- Lower end of the interval image of `w` under the row. -/
noncomputable def Lb (R : Row) (w : Fin 4 → ℝ) : ℝ :=
  lb R.c0 (w 0) + lb R.c1 (w 1) + lb R.c2 (w 2) + lb R.c3 (w 3)
/-- Upper end of the interval image of `w` under the row. -/
noncomputable def Ub (R : Row) (w : Fin 4 → ℝ) : ℝ :=
  ub R.c0 (w 0) + ub R.c1 (w 1) + ub R.c2 (w 2) + ub R.c3 (w 3)

lemma lb_le {m v : ℝ} {a : IV} (hm : IV.mem m a) : lb a v ≤ m * v := by
  unfold lb; rcases le_total 0 v with h | h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hm.1 h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hm.2 h)

lemma le_ub {m v : ℝ} {a : IV} (hm : IV.mem m a) : m * v ≤ ub a v := by
  unfold ub; rcases le_total 0 v with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hm.2 h)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hm.1 h)

lemma lb_lt {m v : ℝ} {a : IV} (hm : IV.smem m a) (hv : v ≠ 0) : lb a v < m * v := by
  unfold lb; rcases lt_or_gt_of_ne hv with h | h
  · exact min_lt_of_right_lt (mul_lt_mul_of_neg_right hm.2 h)
  · exact min_lt_of_left_lt (mul_lt_mul_of_pos_right hm.1 h)

lemma lt_ub {m v : ℝ} {a : IV} (hm : IV.smem m a) (hv : v ≠ 0) : m * v < ub a v := by
  unfold ub; rcases lt_or_gt_of_ne hv with h | h
  · exact lt_max_of_lt_left (mul_lt_mul_of_neg_right hm.1 h)
  · exact lt_max_of_lt_right (mul_lt_mul_of_pos_right hm.2 h)

lemma Row.bounds {x : ℝ} {R : Row} (hx : Row.mem x R w) : Lb R w ≤ x ∧ x ≤ Ub R w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  unfold Lb Ub
  constructor
  · linarith [lb_le (v := w 0) h0, lb_le (v := w 1) h1, lb_le (v := w 2) h2, lb_le (v := w 3) h3]
  · linarith [le_ub (v := w 0) h0, le_ub (v := w 1) h1, le_ub (v := w 2) h2, le_ub (v := w 3) h3]

/-- endpoints realizing `lb`, `ub` -/
noncomputable def eL (a : IV) (v : ℝ) : ℝ := if toR a.lo * v ≤ toR a.hi * v then toR a.lo else toR
    a.hi
/-- The endpoint of `a` that maximises `a · v`. -/
noncomputable def eU (a : IV) (v : ℝ) : ℝ := if toR a.lo * v ≤ toR a.hi * v then toR a.hi else toR
    a.lo

lemma eL_spec (a : IV) (v : ℝ) : eL a v * v = lb a v := by
  unfold eL lb; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_lt (not_le.mp h))).symm
lemma eU_spec (a : IV) (v : ℝ) : eU a v * v = ub a v := by
  unfold eU ub; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

lemma conv_mem {a : IV} (hne : toR a.lo ≤ toR a.hi) (v l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    IV.mem (eL a v + l * (eU a v - eL a v)) a := by
  unfold eL eU; split_ifs <;> constructor <;> nlinarith

lemma Row.mem_of_bounds {x y : ℝ} {R : Row} (hy : Row.mem y R w) (h1 : Lb R w ≤ x)
    (h2 : x ≤ Ub R w) : Row.mem x R w := by
  obtain ⟨m0, m1, m2, m3, h0, h1', h2', h3, -⟩ := hy
  have n0 : toR R.c0.lo ≤ toR R.c0.hi := h0.1.trans h0.2
  have n1 : toR R.c1.lo ≤ toR R.c1.hi := h1'.1.trans h1'.2
  have n2 : toR R.c2.lo ≤ toR R.c2.hi := h2'.1.trans h2'.2
  have n3 : toR R.c3.lo ≤ toR R.c3.hi := h3.1.trans h3.2
  set l := (x - Lb R w) / (Ub R w - Lb R w)
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : l ≤ 1 := by
    rcases (sub_nonneg.mpr (h1.trans h2)).lt_or_eq with h | h
    · rw [div_le_one h]; linarith
    · simp [l, ← h]
  refine ⟨_, _, _, _, conv_mem n0 (w 0) l hl0 hl1, conv_mem n1 (w 1) l hl0 hl1,
    conv_mem n2 (w 2) l hl0 hl1, conv_mem n3 (w 3) l hl0 hl1, ?_⟩
  have e : ∀ (a : IV) (v : ℝ), (eL a v + l * (eU a v - eL a v)) * v = lb a v + l * (ub a v - lb a v)
      :=
    fun a v => by rw [← eL_spec, ← eU_spec]; ring
  rw [e, e, e, e]
  have key : x = Lb R w + l * (Ub R w - Lb R w) := by
    rcases (sub_nonneg.mpr (h1.trans h2)).lt_or_eq with h | h
    · simp only [l]; field_simp; ring
    · have : x = Lb R w := by linarith
      rw [this, ← h]; ring
  rw [key]; unfold Lb Ub; ring

/-- Strict version of `Row.mem`. -/
def Row.smem (x : ℝ) (R : Row) (w : Fin 4 → ℝ) : Prop := Lb R w < x ∧ x < Ub R w

lemma Row.smem_of_inside {x : ℝ} {a b : Row} (h : a.inside b = true) (hx : Row.mem x a w)
    (hw : w ≠ 0) : Row.smem x b w := by
  unfold Row.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  have s0 := IV.smem_of_inside i0 h0
  have s1 := IV.smem_of_inside i1 h1
  have s2 := IV.smem_of_inside i2 h2
  have s3 := IV.smem_of_inside i3 h3
  have hk : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
    by_contra hc; push Not at hc; apply hw; funext k
    fin_cases k <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  unfold Row.smem Lb Ub
  have a0 := lb_le (v := w 0) (IV.mem_of_smem s0)
  have a1 := lb_le (v := w 1) (IV.mem_of_smem s1)
  have a2 := lb_le (v := w 2) (IV.mem_of_smem s2)
  have a3 := lb_le (v := w 3) (IV.mem_of_smem s3)
  have b0 := le_ub (v := w 0) (IV.mem_of_smem s0)
  have b1 := le_ub (v := w 1) (IV.mem_of_smem s1)
  have b2 := le_ub (v := w 2) (IV.mem_of_smem s2)
  have b3 := le_ub (v := w 3) (IV.mem_of_smem s3)
  rcases hk with hk | hk | hk | hk
  · have := lb_lt s0 hk; have := lt_ub s0 hk; constructor <;> linarith
  · have := lb_lt s1 hk; have := lt_ub s1 hk; constructor <;> linarith
  · have := lb_lt s2 hk; have := lt_ub s2 hk; constructor <;> linarith
  · have := lb_lt s3 hk; have := lt_ub s3 hk; constructor <;> linarith

lemma IV.ne_spec {a : IV} (h : a.ne = true) : toR a.lo ≤ toR a.hi := by
  unfold IV.ne at h; exact toR_le (of_decide_eq_true h)

lemma Row.nonempty {R : Row} (h : R.ne = true) : ∃ y, Row.mem y R w := by
  unfold Row.ne at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  exact ⟨_, _, _, _, _, ⟨le_rfl, IV.ne_spec i0⟩, ⟨le_rfl, IV.ne_spec i1⟩, ⟨le_rfl, IV.ne_spec i2⟩,
    ⟨le_rfl, IV.ne_spec i3⟩, rfl⟩

lemma Row.mem_of_smem {x : ℝ} {R : Row} (h : Row.smem x R w) (hne : R.ne = true) :
    Row.mem x R w := by
  obtain ⟨y, hy⟩ := Row.nonempty (w := w) hne
  exact Row.mem_of_bounds hy h.1.le h.2.le

lemma Row.zero_mem {R : Row} (hne : R.ne = true) : Row.mem 0 R 0 := by
  obtain ⟨y, m0, m1, m2, m3, h0, h1, h2, h3, -⟩ := Row.nonempty (w := 0) hne
  exact ⟨m0, m1, m2, m3, h0, h1, h2, h3, by simp⟩

end

end Fig8C
