/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Checker
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Interval

(section `IV` of the figure-eight soundness proof)
-/

@[expose] public section

namespace Fig8C

/-! ### semantics -/

/-- The real number `n / 2^80` represented by a fixed-point integer. -/
noncomputable def toR (n : Int) : ℝ := (n : ℝ) / 2 ^ 80

/-- The real number lies in the interval. -/
def IV.mem (x : ℝ) (a : IV) : Prop := toR a.lo ≤ x ∧ x ≤ toR a.hi

lemma S_pos : (0 : ℝ) < 2 ^ 80 := by positivity
lemma S_cast : ((S : Int) : ℝ) = 2 ^ 80 := by norm_num [S]
lemma S2_cast : ((S2 : Int) : ℝ) = 2 ^ 80 * 2 ^ 80 := by norm_num [S2]

lemma toR_add (m n : Int) : toR (m + n) = toR m + toR n := by simp [toR, add_div]
lemma toR_sub (m n : Int) : toR (m - n) = toR m - toR n := by simp [toR, sub_div]
lemma toR_neg (n : Int) : toR (-n) = -toR n := by simp [toR, neg_div]
lemma toR_le {m n : Int} (h : m ≤ n) : toR m ≤ toR n := by
  unfold toR; gcongr
lemma toR_lt {m n : Int} (h : m < n) : toR m < toR n := by
  unfold toR; gcongr
lemma toR_nonneg {n : Int} (h : 0 ≤ n) : 0 ≤ toR n := by
  have := toR_le h; simpa [toR] using this
lemma toR_nonpos {n : Int} (h : n ≤ 0) : toR n ≤ 0 := by
  have := toR_le h; simpa [toR] using this
lemma toR_pos {n : Int} (h : 0 < n) : 0 < toR n := by
  have := toR_lt h; simpa [toR] using this

lemma fdiv_le (p : Int) : toR (fdiv p) ≤ (p : ℝ) / (2 ^ 80 * 2 ^ 80) := by
  unfold toR fdiv
  have hS : (0 : Int) < S := by simp [S]
  have h := Int.ediv_mul_le p hS.ne'
  have h' : ((p / S : Int) : ℝ) * (2 ^ 80) ≤ p := by
    rw [← S_cast]; exact_mod_cast h
  rw [div_le_div_iff₀ S_pos (by positivity)]
  nlinarith [S_pos]

lemma le_cdiv (p : Int) : (p : ℝ) / (2 ^ 80 * 2 ^ 80) ≤ toR (cdiv p) := by
  have := fdiv_le (-p)
  unfold toR cdiv at *
  unfold fdiv at this
  push_cast at *
  linarith

lemma IV.add_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x + y) (a.add b) := by
  unfold IV.mem IV.add at *; simp only [toR_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma IV.sub_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x - y) (a.sub b) := by
  unfold IV.mem IV.sub at *; simp only [toR_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma IV.neg_mem {x : ℝ} {a : IV} (hx : IV.mem x a) : IV.mem (-x) a.neg := by
  unfold IV.mem IV.neg at *; simp only [toR_neg]; constructor <;> linarith [hx.1, hx.2]

lemma mul_bounds {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have : a * y ≤ x * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * c ≤ a * y := by nlinarith
        simp only [min_le_iff]; left; left; linarith
      · have : a * d ≤ a * y := by nlinarith
        simp only [min_le_iff]; left; right; linarith
    · have : b * y ≤ x * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * c ≤ b * y := by nlinarith
        simp only [min_le_iff]; right; left; linarith
      · have : b * d ≤ b * y := by nlinarith
        simp only [min_le_iff]; right; right; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have : x * y ≤ b * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * y ≤ b * d := by nlinarith
        simp only [le_max_iff]; right; right; linarith
      · have : b * y ≤ b * c := by nlinarith
        simp only [le_max_iff]; right; left; linarith
    · have : x * y ≤ a * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * y ≤ a * d := by nlinarith
        simp only [le_max_iff]; left; right; linarith
      · have : a * y ≤ a * c := by nlinarith
        simp only [le_max_iff]; left; left; linarith

lemma toR_mul_toR (m n : Int) : toR m * toR n = ((m * n : Int) : ℝ) / (2 ^ 80 * 2 ^ 80) := by
  unfold toR; push_cast; field_simp

lemma cast_min4 (a b c d : Int) : ((min4 a b c d : Int) : ℝ) =
    min (min (a : ℝ) b) (min (c : ℝ) d) := by simp only [min4, Int.cast_min]
lemma cast_max4 (a b c d : Int) : ((max4 a b c d : Int) : ℝ) =
    max (max (a : ℝ) b) (max (c : ℝ) d) := by simp only [max4, Int.cast_max]

lemma IV.mul_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x * y) (a.mul b) := by
  have hb := mul_bounds hx hy
  simp only [toR_mul_toR] at hb
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  constructor
  · refine (fdiv_le _).trans ?_
    rw [cast_min4, div_le_iff₀ hD]
    have := hb.1
    simp only [min_le_iff] at this ⊢
    rcases this with (h | h) | (h | h) <;> [left; left; right; right] <;>
      [left; right; left; right] <;> rwa [div_le_iff₀ hD] at h
  · refine le_trans ?_ (le_cdiv _)
    rw [cast_max4, le_div_iff₀ hD]
    have := hb.2
    simp only [le_max_iff] at this ⊢
    rcases this with (h | h) | (h | h) <;> [left; left; right; right] <;>
      [left; right; left; right] <;> rwa [le_div_iff₀ hD] at h

lemma IV.sq_mem {x : ℝ} {a : IV} (hx : IV.mem x a) : IV.mem (x ^ 2) a.sq := by
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  obtain ⟨h1, h2⟩ := hx
  unfold IV.sq
  split_ifs with ha hb
  · have h0 : 0 ≤ toR a.lo := toR_nonneg ha
    constructor
    · refine (fdiv_le _).trans ?_
      rw [← toR_mul_toR]; nlinarith
    · refine le_trans ?_ (le_cdiv _)
      rw [← toR_mul_toR]; nlinarith
  · have h0 : toR a.hi ≤ 0 := toR_nonpos hb
    constructor
    · refine (fdiv_le _).trans ?_
      rw [← toR_mul_toR]; nlinarith
    · refine le_trans ?_ (le_cdiv _)
      rw [← toR_mul_toR]; nlinarith
  · constructor
    · simp only [toR, Int.cast_zero, zero_div]; positivity
    · refine le_trans ?_ (le_cdiv _)
      push_cast
      rw [← max_div_div_right hD.le]
      have e1 : (a.lo : ℝ) * a.lo / (2 ^ 80 * 2 ^ 80) = toR a.lo * toR a.lo := by
        unfold toR; ring
      have e2 : (a.hi : ℝ) * a.hi / (2 ^ 80 * 2 ^ 80) = toR a.hi * toR a.hi := by
        unfold toR; ring
      rw [e1, e2]
      rcases le_total 0 x with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)

lemma IV.inv_mem {x : ℝ} {a : IV} (hx : IV.mem x a) (hpos : 0 < a.lo) :
    IV.mem x⁻¹ a.inv := by
  obtain ⟨h1, h2⟩ := hx
  have hlo : 0 < toR a.lo := toR_pos hpos
  have hxp : 0 < x := lt_of_lt_of_le hlo h1
  have hhi : 0 < a.hi := by
    by_contra hc; push Not at hc
    linarith [toR_nonpos hc]
  have hhiR : (0 : ℝ) < a.hi := by exact_mod_cast hhi
  have hloR : (0 : ℝ) < a.lo := by exact_mod_cast hpos
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  unfold IV.inv IV.mem toR at *
  rw [div_le_iff₀ S_pos] at h1
  rw [le_div_iff₀ S_pos] at h2
  have hy : x * x⁻¹ = 1 := mul_inv_cancel₀ hxp.ne'
  have hyp : 0 < x⁻¹ := inv_pos.mpr hxp
  constructor
  · have e := Int.ediv_mul_le S2 hhi.ne'
    have e' : ((S2 / a.hi : Int) : ℝ) * a.hi ≤ 2 ^ 80 * 2 ^ 80 := by
      rw [← S2_cast]; exact_mod_cast e
    change ((S2 / a.hi : Int) : ℝ) / 2 ^ 80 ≤ x⁻¹
    rw [div_le_iff₀ S_pos]
    set q : ℝ := ((S2 / a.hi : Int) : ℝ)
    rcases le_or_gt q 0 with hq | hq
    · nlinarith
    · have h3 : q * x * 2 ^ 80 ≤ 2 ^ 80 * 2 ^ 80 := by nlinarith
      have h4 : q * x ≤ 2 ^ 80 := by nlinarith
      calc q = q * x * x⁻¹ := by rw [mul_assoc, hy, mul_one]
        _ ≤ 2 ^ 80 * x⁻¹ := by gcongr
        _ = x⁻¹ * 2 ^ 80 := by ring
  · have e := Int.ediv_mul_le (-S2) hpos.ne'
    have e' : (((-S2) / a.lo : Int) : ℝ) * a.lo ≤ -(2 ^ 80 * 2 ^ 80) := by
      rw [← S2_cast]; exact_mod_cast e
    change x⁻¹ ≤ ((-((-S2) / a.lo) : Int) : ℝ) / 2 ^ 80
    rw [le_div_iff₀ S_pos]
    push_cast
    set r : ℝ := (((-S2) / a.lo : Int) : ℝ)
    have hr : 0 < -r := by nlinarith
    have h3 : 2 ^ 80 * 2 ^ 80 ≤ -r * (x * 2 ^ 80) := by nlinarith
    have h4 : 2 ^ 80 ≤ -r * x := by nlinarith
    calc x⁻¹ * 2 ^ 80 ≤ x⁻¹ * (-r * x) := by gcongr
      _ = -r := by rw [mul_comm (-r), ← mul_assoc, mul_comm x⁻¹, hy, one_mul]

lemma sqLo_sq (n : Nat) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp

lemma le_sqHi_sq (n : Nat) : n ≤ sqHi n * sqHi n := by
  unfold sqHi; split_ifs with h
  · exact h
  · nlinarith

lemma toNat_cast_ge (a : Int) : (a : ℝ) ≤ ((a.toNat : ℕ) : ℝ) := by
  have : a ≤ (a.toNat : Int) := Int.self_le_toNat a
  exact_mod_cast this

lemma toNat_cast_le {a : Int} (h : 0 ≤ a) : ((a.toNat : ℕ) : ℝ) = a := by
  have : ((a.toNat : ℕ) : Int) = a := Int.toNat_of_nonneg h
  exact_mod_cast this

lemma S_toNat : ((S.toNat : ℕ) : ℝ) = 2 ^ 80 := by
  rw [toNat_cast_le (by norm_num [S])]; exact S_cast

lemma IV.sqrt_mem {x : ℝ} {a : IV} (hx : IV.mem x a) (h0 : 0 ≤ x) :
    IV.mem (Real.sqrt x) a.sqrt := by
  obtain ⟨h1, h2⟩ := hx
  unfold IV.sqrt IV.mem toR
  simp only [Int.cast_natCast]
  constructor
  · set r := sqLo (a.lo.toNat * S.toNat)
    have hr : ((r * r : ℕ) : ℝ) ≤ ((a.lo.toNat * S.toNat : ℕ) : ℝ) := by exact_mod_cast sqLo_sq _
    push_cast at hr
    rw [S_toNat] at hr
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    rw [div_le_iff₀ (by positivity)]
    rcases le_total 0 a.lo with hl | hl
    · rw [toNat_cast_le hl] at hr
      have : (a.lo : ℝ) ≤ x * 2 ^ 80 := by unfold toR at h1; rwa [div_le_iff₀ S_pos] at h1
      nlinarith
    · have : a.lo.toNat = 0 := Int.toNat_of_nonpos hl
      rw [this] at hr; simp at hr
      nlinarith
  · set r := sqHi (a.hi.toNat * S.toNat)
    have hr : ((a.hi.toNat * S.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast le_sqHi_sq _
    push_cast at hr
    rw [S_toNat] at hr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hx2 : x * 2 ^ 80 ≤ a.hi := by unfold toR at h2; rwa [le_div_iff₀ S_pos] at h2
    have := toNat_cast_ge a.hi
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith

lemma IV.hull_left {x : ℝ} {a b : IV} (hx : IV.mem x a) : IV.mem x (a.hull b) := by
  unfold IV.hull IV.mem at *
  exact ⟨(toR_le (min_le_left _ _)).trans hx.1, hx.2.trans (toR_le (le_max_left _ _))⟩

lemma IV.hull_right {x : ℝ} {a b : IV} (hx : IV.mem x b) : IV.mem x (a.hull b) := by
  unfold IV.hull IV.mem at *
  exact ⟨(toR_le (min_le_right _ _)).trans hx.1, hx.2.trans (toR_le (le_max_right _ _))⟩

lemma IV.infl_mem {x : ℝ} {a : IV} {e : Int} (he : 0 ≤ e) (hx : IV.mem x a) :
    IV.mem x (a.infl e) := by
  unfold IV.infl IV.mem at *
  exact ⟨(toR_le (show a.lo - e ≤ a.lo by omega)).trans hx.1,
      hx.2.trans (toR_le (show a.hi ≤ a.hi + e by omega))⟩

/-- strict membership -/
def IV.smem (x : ℝ) (a : IV) : Prop := toR a.lo < x ∧ x < toR a.hi

lemma IV.smem_of_inside {x : ℝ} {a b : IV} (h : a.inside b = true) (hx : IV.mem x a) :
    IV.smem x b := by
  unfold IV.inside at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(toR_lt h.1).trans_le hx.1, hx.2.trans_lt (toR_lt h.2)⟩

lemma IV.mem_of_smem {x : ℝ} {a : IV} (h : IV.smem x a) : IV.mem x a := ⟨h.1.le, h.2.le⟩

end Fig8C
