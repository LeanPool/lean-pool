/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Lines and circles over a field with square roots

A subfield of `ℂ` is called Euclidean here when it contains `i`, the conjugates of its elements and
the square roots of its nonnegative real elements. The intersections of the lines and circles drawn
from its points belong to it: this is the part of the theorem where the ruler is replaced by a
computation.
-/

@[expose] public section

open Complex ComplexConjugate

namespace MohrMascheroni

/-- A subfield of `ℂ` that contains `i`, the conjugates of its elements, and the square roots of
its nonnegative real elements. -/
structure IsEuclideanSubfield (F : Subfield ℂ) : Prop where
  I_mem : I ∈ F
  conj_mem : ∀ {z : ℂ}, z ∈ F → conj z ∈ F
  sqrt_mem : ∀ {x : ℝ}, 0 ≤ x → (x : ℂ) ∈ F → (√x : ℂ) ∈ F

/-- A set closed under the compass is a Euclidean field. -/
theorem CompassClosed.isEuclideanSubfield {K : Set ℂ} (hK : CompassClosed K) :
    IsEuclideanSubfield hK.subfield :=
  ⟨hK.I_mem, hK.conj_mem, hK.sqrt_mem⟩

/-- A point of the line through `a` and `b` is `a + t (b - a)` with `t` real. -/
theorem exists_real_of_mem_line {a b z : ℂ} (h : z ∈ line[ℝ, a, b]) :
    ∃ t : ℝ, z = a + t * (b - a) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  refine ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, add_comm]

theorem mem_line_of_real (a b : ℂ) (t : ℝ) : a + t * (b - a) ∈ line[ℝ, a, b] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, add_comm]

/-- The direction of one line is a real multiple of that of the other when the two have the same
cross product. -/
theorem exists_real_mul_of_cross_eq_zero {u v : ℂ} (hu : u ≠ 0)
    (h : conj u * v - u * conj v = 0) : ∃ t : ℝ, v = t * u := by
  have hu' : conj u ≠ 0 := (map_ne_zero _).2 hu
  obtain ⟨t, ht⟩ := conj_eq_iff_real.1 (show conj (v / u) = v / u by
    rw [map_div₀, div_eq_div_iff hu' hu]
    linear_combination -h)
  exact ⟨t, by rw [← ht, div_mul_cancel₀ _ hu]⟩

namespace IsEuclideanSubfield

variable {F : Subfield ℂ} (hF : IsEuclideanSubfield F)

include hF

theorem normSq_mem {z : ℂ} (hz : z ∈ F) : ((normSq z : ℝ) : ℂ) ∈ F := by
  rw [← mul_conj]
  exact F.mul_mem hz (hF.conj_mem hz)

omit hF in
theorem half_mem (F : Subfield ℂ) : (1 / 2 : ℂ) ∈ F := by
  have h : (2 : ℂ) ∈ F := by rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
  exact F.div_mem F.one_mem h

theorem re_mem {z : ℂ} (hz : z ∈ F) : (z.re : ℂ) ∈ F := by
  have h := F.mul_mem (F.add_mem hz (hF.conj_mem hz)) (half_mem F)
  convert h using 1
  rw [add_conj]
  push_cast
  ring

theorem im_mem {z : ℂ} (hz : z ∈ F) : (z.im : ℂ) ∈ F := by
  have h := hF.re_mem (F.mul_mem (F.neg_mem hF.I_mem) hz)
  convert h using 2
  simp

theorem sq_dist_mem {d e : ℂ} (hd : d ∈ F) (he : e ∈ F) : ((dist d e ^ 2 : ℝ) : ℂ) ∈ F := by
  rw [dist_eq, ← normSq_eq_norm_sq]
  exact hF.normSq_mem (F.sub_mem hd he)

/-- A real number whose square belongs to the field belongs to it. -/
theorem mem_of_sq_mem {x : ℝ} (h : ((x ^ 2 : ℝ) : ℂ) ∈ F) : (x : ℂ) ∈ F := by
  have h1 := hF.sqrt_mem (sq_nonneg x) h
  rw [Real.sqrt_sq_eq_abs] at h1
  rcases abs_choice x with h2 | h2 <;> rw [h2] at h1
  · exact h1
  · rw [ofReal_neg] at h1
    exact neg_mem_iff.1 h1

/-- **The intersection of two lines.** -/
theorem lineLine_mem {a b c d z : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) (h : z ∈ line[ℝ, a, b])
    (h' : z ∈ line[ℝ, c, d]) : z ∈ F := by
  obtain ⟨t, ht⟩ := exists_real_of_mem_line h
  obtain ⟨s, hs⟩ := exists_real_of_mem_line h'
  have hD : conj (b - a) * (d - c) - (b - a) * conj (d - c) ≠ 0 := by
    intro h0
    have hu : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    obtain ⟨k, hk⟩ := exists_real_mul_of_cross_eq_zero hu h0
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [ofReal_zero, zero_mul] at hk
      exact hcd (sub_eq_zero.1 hk).symm
    have hk0' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0
    apply hne
    have h1 : c ∈ line[ℝ, a, b] := by
      convert mem_line_of_real a b (t - s * k) using 1
      push_cast
      linear_combination ht - hs - s * hk
    have h2 : d ∈ line[ℝ, a, b] := by
      convert mem_line_of_real a b (t - s * k + k) using 1
      push_cast
      linear_combination ht - hs + (1 - s) * hk
    have h3 : a ∈ line[ℝ, c, d] := by
      convert mem_line_of_real c d (s - t / k) using 1
      push_cast
      field_simp
      linear_combination k * hs - k * ht + t * hk
    have h4 : b ∈ line[ℝ, c, d] := by
      convert mem_line_of_real c d (s - t / k + 1 / k) using 1
      push_cast
      field_simp
      linear_combination k * hs - k * ht - (1 - t) * hk
    exact le_antisymm (affineSpan_pair_le_of_mem_of_mem h3 h4)
      (affineSpan_pair_le_of_mem_of_mem h1 h2)
  have hts : (t : ℂ) = (conj (c - a) * (d - c) - (c - a) * conj (d - c)) /
      (conj (b - a) * (d - c) - (b - a) * conj (d - c)) := by
    rw [eq_div_iff hD]
    have h1 : t * (b - a) = (c - a) + s * (d - c) := by linear_combination hs - ht
    have h2 : t * conj (b - a) = conj (c - a) + s * conj (d - c) := by
      simpa only [map_mul, map_add, conj_ofReal] using congrArg conj h1
    linear_combination (d - c) * h2 - conj (d - c) * h1
  rw [ht]
  refine F.add_mem ha (F.mul_mem ?_ (F.sub_mem hb ha))
  rw [hts]
  have h1 := F.sub_mem hc ha
  have h2 := F.sub_mem hb ha
  have h3 := F.sub_mem hd hc
  exact F.div_mem (F.sub_mem (F.mul_mem (hF.conj_mem h1) h3) (F.mul_mem h1 (hF.conj_mem h3)))
    (F.sub_mem (F.mul_mem (hF.conj_mem h2) h3) (F.mul_mem h2 (hF.conj_mem h3)))

/-- **The intersections of a line and a circle.** -/
theorem lineCircle_mem {a b c d e z : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (he : e ∈ F) (hab : a ≠ b) (h : z ∈ line[ℝ, a, b]) (h' : dist z c = dist d e) : z ∈ F := by
  obtain ⟨t, ht⟩ := exists_real_of_mem_line h
  have hu : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hA0 : normSq (b - a) ≠ 0 := normSq_eq_zero.not.2 hu
  -- twice the real part of `conj (b - a) * (a - c)` is the middle coefficient
  have hB := hF.re_mem (F.mul_mem (hF.conj_mem (F.sub_mem hb ha)) (F.sub_mem ha hc))
  have hA := hF.normSq_mem (F.sub_mem hb ha)
  have hC := hF.normSq_mem (F.sub_mem ha hc)
  have hR := hF.sq_dist_mem hd he
  have key : normSq (b - a) * t ^ 2 + 2 * (conj (b - a) * (a - c)).re * t + normSq (a - c) =
      dist d e ^ 2 := by
    rw [← h', dist_eq, ← normSq_eq_norm_sq, ht]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im]
    ring
  generalize normSq (b - a) = A at *
  generalize (conj (b - a) * (a - c)).re = B at *
  generalize normSq (a - c) = C at *
  generalize dist d e ^ 2 = R at *
  have h1 : ((A * t + B : ℝ) : ℂ) ∈ F := by
    refine hF.mem_of_sq_mem ?_
    rw [show (A * t + B) ^ 2 = B * B - A * (C - R) by linear_combination A * key]
    push_cast
    exact F.sub_mem (F.mul_mem hB hB) (F.mul_mem hA (F.sub_mem hC hR))
  have h2 : (t : ℂ) = ((A * t + B : ℝ) - B) / A := by
    have : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA0
    push_cast
    field_simp
    ring
  rw [ht, h2]
  exact F.add_mem ha (F.mul_mem (F.div_mem (F.sub_mem h1 hB) hA) (F.sub_mem hb ha))

/-- **The intersections of two circles.** -/
theorem circleCircle_mem {c d e c' d' e' z : ℂ} (hc : c ∈ F) (hd : d ∈ F) (he : e ∈ F)
    (hc' : c' ∈ F) (hd' : d' ∈ F) (he' : e' ∈ F) (hne : c ≠ c') (h : dist z c = dist d e)
    (h' : dist z c' = dist d' e') : z ∈ F := by
  have hu : c' - c ≠ 0 := sub_ne_zero.2 hne.symm
  have hA0 : normSq (c' - c) ≠ 0 := normSq_eq_zero.not.2 hu
  have hA := hF.normSq_mem (F.sub_mem hc' hc)
  have hR := hF.sq_dist_mem hd he
  have hR' := hF.sq_dist_mem hd' he'
  obtain ⟨w, hw⟩ : ∃ w, w = (z - c) / (c' - c) := ⟨_, rfl⟩
  have hz : z = c + w * (c' - c) := by rw [hw, div_mul_cancel₀ _ hu]; ring
  have h1 : (w.re * w.re + w.im * w.im) * normSq (c' - c) = dist d e ^ 2 := by
    rw [← h, dist_eq, ← normSq_eq_norm_sq, hz, add_sub_cancel_left, normSq_mul, normSq_apply w]
  have h2 : ((w.re - 1) * (w.re - 1) + w.im * w.im) * normSq (c' - c) = dist d' e' ^ 2 := by
    rw [← h', dist_eq, ← normSq_eq_norm_sq, hz,
      show c + w * (c' - c) - c' = (w - 1) * (c' - c) by ring, normSq_mul, normSq_apply (w - 1)]
    simp
  generalize normSq (c' - c) = A at *
  generalize dist d e ^ 2 = R at *
  generalize dist d' e' ^ 2 = R' at *
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA0
  have hre : (w.re : ℂ) ∈ F := by
    have h3 : w.re = ((R - R') / A + 1) * (1 / 2) := by
      field_simp
      linear_combination h1 - h2
    rw [h3]
    push_cast
    exact F.mul_mem (F.add_mem (F.div_mem (F.sub_mem hR hR') hA) F.one_mem) (half_mem F)
  have him : (w.im : ℂ) ∈ F := by
    refine hF.mem_of_sq_mem ?_
    rw [show w.im ^ 2 = R / A - w.re * w.re by field_simp; linear_combination h1]
    push_cast
    exact F.sub_mem (F.div_mem hR hA) (F.mul_mem hre hre)
  rw [hz, ← re_add_im w]
  exact F.add_mem hc (F.mul_mem (F.add_mem hre (F.mul_mem him hF.I_mem)) (F.sub_mem hc' hc))

end IsEuclideanSubfield

end MohrMascheroni
