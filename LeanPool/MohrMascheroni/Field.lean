/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of the compass

A set of points closed under the intersection of circles that contains `0` and `1` is a subfield of
`ℂ` (`CompassClosed.subfield`), stable under conjugation, with `i` and the square roots of its
nonnegative real numbers. No line is drawn:

* `z + w` is the fourth vertex of a parallelogram;
* `1 / conj z` is the inverse of `z` in the unit circle, found by Mascheroni's way when `z` is
  farther than `1/2` from `0`, and otherwise from a multiple of `z`;
* products come from `1 / z - 1 / (z + 1) = 1 / (z ^ 2 + z)`;
* for a real `x > 0`, the circles of radius `(x + 1) / 2` about `0` and `x - 1` meet in the point
  `(x - 1) / 2 + i √x`.
-/

@[expose] public section

open Complex ComplexConjugate

namespace MohrMascheroni

/-- A set that contains `0`, `1` and the intersections of circles about its points, whose radii
are distances of its points. -/
structure CompassClosed (K : Set ℂ) : Prop where
  zero_mem : (0 : ℂ) ∈ K
  one_mem : (1 : ℂ) ∈ K
  circle_mem : ∀ {c d e c' d' e' z : ℂ}, c ∈ K → d ∈ K → e ∈ K → c' ∈ K → d' ∈ K → e' ∈ K →
    c ≠ c' → dist z c = dist d e → dist z c' = dist d' e' → z ∈ K

namespace CompassClosed

variable {K : Set ℂ} (hK : CompassClosed K) {z w : ℂ}

include hK

theorem conj_mem (hz : z ∈ K) : conj z ∈ K := by
  refine hK.circle_mem hK.zero_mem hz hK.zero_mem hK.one_mem hz hK.one_mem zero_ne_one ?_ ?_
  · rw [dist_zero_right, dist_zero_right, norm_conj]
  · rw [dist_eq, dist_eq, ← norm_conj, map_sub, conj_conj, map_one]

theorem mul_mem_of_norm_eq_one {ω : ℂ} (h1 : ‖ω‖ = 1) (h2 : ‖1 - ω‖ = 1) (hz : z ∈ K) :
    ω * z ∈ K := by
  by_cases h0 : z = 0
  · rw [h0, mul_zero]; exact hK.zero_mem
  refine hK.circle_mem hK.zero_mem hz hK.zero_mem hz hz hK.zero_mem (Ne.symm h0) ?_ ?_
  · rw [dist_zero_right, dist_zero_right, norm_mul, h1, one_mul]
  · rw [dist_zero_right, dist_eq, show ω * z - z = -((1 - ω) * z) by ring, norm_neg, norm_mul,
      h2, one_mul]

theorem add_mem_of_ne (hz : z ∈ K) (hw : w ∈ K) (h : z ≠ w) : z + w ∈ K := by
  refine hK.circle_mem hz hw hK.zero_mem hw hz hK.zero_mem h ?_ ?_
  · rw [dist_eq, dist_zero_right, add_sub_cancel_left]
  · rw [dist_eq, dist_zero_right, add_sub_cancel_right]

theorem add_self_mem (hz : z ∈ K) : z + z ∈ K := by
  by_cases h0 : z = 0
  · rw [h0, add_zero]; exact hK.zero_mem
  have h1 := sixthRoot_add_conj
  have h2 : sixthRoot * z ∈ K :=
    hK.mul_mem_of_norm_eq_one norm_sixthRoot norm_one_sub_sixthRoot hz
  have h3 : conj sixthRoot * z ∈ K :=
    hK.mul_mem_of_norm_eq_one (by rw [norm_conj, norm_sixthRoot])
      (by rw [← h1, add_sub_cancel_right, norm_sixthRoot]) hz
  have h4 : conj sixthRoot * z + z ∈ K := by
    refine hK.add_mem_of_ne h3 hz fun h ↦ ?_
    have h5 : conj sixthRoot = 1 := mul_right_cancel₀ h0 (h.trans (one_mul z).symm)
    have h6 := norm_sixthRoot
    rw [h5, add_eq_right] at h1
    rw [h1, norm_zero] at h6
    exact zero_ne_one h6
  have h5 : sixthRoot * z + (conj sixthRoot * z + z) ∈ K := by
    refine hK.add_mem_of_ne h2 h4 fun h ↦ ?_
    have h6 : sixthRoot = conj sixthRoot + 1 :=
      mul_right_cancel₀ h0 (by linear_combination h)
    have h7 := congrArg Complex.re h6
    simp at h7
  convert h5 using 1
  linear_combination -z * h1

theorem add_mem (hz : z ∈ K) (hw : w ∈ K) : z + w ∈ K := by
  by_cases h : z = w
  · rw [← h]; exact hK.add_self_mem hz
  · exact hK.add_mem_of_ne hz hw h

theorem neg_mem (hz : z ∈ K) : -z ∈ K := by
  by_cases h0 : z = 0
  · rw [h0, neg_zero]; exact hK.zero_mem
  refine hK.circle_mem hK.zero_mem hz hK.zero_mem hz (hK.add_self_mem hz) hK.zero_mem
    (Ne.symm h0) ?_ ?_
  · rw [dist_zero_right, dist_zero_right, norm_neg]
  · rw [dist_eq, dist_zero_right, show -z - z = -(z + z) by ring, norm_neg]

theorem natCast_mul_mem (hz : z ∈ K) (n : ℕ) : (n : ℂ) * z ∈ K := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact hK.zero_mem
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact hK.add_mem ih hz

/-- **Inversion in the unit circle** with the compass, for a point farther than `1/2` from `0`. The
circle about `z` through `0` meets the unit circle in two points, and the circles about these
points through `0` meet again in the inverse of `z`. -/
theorem inv_conj_mem_of_lt (hz : z ∈ K) (h : 1 / 2 < ‖z‖) : (conj z)⁻¹ ∈ K := by
  have hpos : 0 < ‖z‖ := by linarith
  have hz0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * ‖z‖) := ⟨_, rfl⟩
  have htz : 2 * t * ‖z‖ = 1 := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(1 - t ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 - t ^ 2 := by rw [hs]; exact Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = z / ‖z‖ := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, norm_real, norm_norm, div_self hpos.ne']
  have hzv : z = ‖z‖ * v := by rw [hv]; field_simp
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  have norm_eq (x y : ℝ) (hy : y ^ 2 = s ^ 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : x ^ 2 + s ^ 2 = ρ ^ 2) :
      ‖(⟨x, y⟩ : ℂ) * v‖ = ρ := by
    rw [norm_mul, hv1, mul_one, ← sq_eq_sq₀ (norm_nonneg _) hρ, ← normSq_eq_norm_sq, normSq_apply]
    linear_combination hx + hy
  have meet (y : ℝ) (hy : y ^ 2 = s ^ 2) : (⟨t, y⟩ : ℂ) * v ∈ K := by
    refine hK.circle_mem hK.zero_mem hK.one_mem hK.zero_mem hz hz hK.zero_mem
      (norm_pos_iff.1 hpos).symm ?_ ?_
    · rw [dist_zero_right, dist_zero_right, norm_one]
      exact norm_eq t y hy zero_le_one (by linarith)
    · rw [dist_zero_right, dist_eq]
      have h1 : (⟨t, y⟩ : ℂ) * v - z = (⟨t - ‖z‖, y⟩ : ℂ) * v := by
        conv_lhs => rw [hzv]
        rw [← sub_mul]
        congr 1
        apply Complex.ext <;> simp
      rw [h1]
      exact norm_eq _ y hy hpos.le (by linear_combination hs2 - htz)
  have hvv : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv1]; simp
  have htz' : 2 * (t : ℂ) * ‖z‖ = 1 := by exact_mod_cast htz
  have hinv : (conj z)⁻¹ = 2 * t * v := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : conj z = ‖z‖ * conj v := by rw [hzv, map_mul, conj_ofReal, ← hzv]
    rw [h1]
    linear_combination (2 * (t : ℂ) * ‖z‖) * hvv + htz'
  have far (y : ℝ) (hy : y ^ 2 = s ^ 2) :
      dist (conj z)⁻¹ ((⟨t, y⟩ : ℂ) * v) = dist 0 ((⟨t, y⟩ : ℂ) * v) := by
    have h1 : (conj z)⁻¹ - (⟨t, y⟩ : ℂ) * v = (⟨t, -y⟩ : ℂ) * v := by
      rw [hinv, ← sub_mul]
      congr 1
      apply Complex.ext <;> simp
      ring
    rw [dist_eq, h1, dist_zero_left, norm_eq t (-y) (by linear_combination hy) zero_le_one
      (by linarith), norm_eq t y hy zero_le_one (by linarith)]
  refine hK.circle_mem (meet s rfl) hK.zero_mem (meet s rfl) (meet (-s) (neg_sq s)) hK.zero_mem
    (meet (-s) (neg_sq s)) (fun h ↦ ?_) (far s rfl) (far (-s) (neg_sq s))
  have h1 := congrArg Complex.im (mul_right_cancel₀ hv0 h)
  simp only at h1
  linarith

theorem inv_mem (hz : z ∈ K) : z⁻¹ ∈ K := by
  by_cases h0 : z = 0
  · rw [h0, inv_zero]; exact hK.zero_mem
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖z‖)
  have h1 : 1 < n * ‖z‖ := by rwa [div_lt_iff₀ hpos] at hn
  have hn0 : (n : ℂ) ≠ 0 := by
    intro h
    rw [Nat.cast_eq_zero.1 h, Nat.cast_zero, zero_mul] at h1
    linarith
  have h2 : 1 / 2 < ‖(n : ℂ) * z‖ := by rw [norm_mul, norm_natCast]; linarith
  have h3 := hK.natCast_mul_mem
    (hK.conj_mem (hK.inv_conj_mem_of_lt (hK.natCast_mul_mem hz n) h2)) n
  convert h3 using 1
  rw [map_inv₀, conj_conj]
  field_simp

theorem half_mem (hz : z ∈ K) : z / 2 ∈ K := by
  have h := hK.inv_mem (hK.add_self_mem (hK.inv_mem hz))
  convert h using 1
  rw [← two_mul, mul_inv, inv_inv]
  ring

theorem sq_mem (hz : z ∈ K) : z ^ 2 ∈ K := by
  by_cases h0 : z = 0
  · rw [h0, zero_pow two_ne_zero]; exact hK.zero_mem
  by_cases h1 : z + 1 = 0
  · rw [eq_neg_of_add_eq_zero_left h1, neg_one_sq]; exact hK.one_mem
  have h2 : z⁻¹ + -(z + 1)⁻¹ ∈ K :=
    hK.add_mem (hK.inv_mem hz) (hK.neg_mem (hK.inv_mem (hK.add_mem hz hK.one_mem)))
  have h3 := hK.add_mem (hK.inv_mem h2) (hK.neg_mem hz)
  convert h3 using 1
  have h4 : z⁻¹ + -(z + 1)⁻¹ = (z * (z + 1))⁻¹ := by field_simp; ring
  rw [h4, inv_inv]
  ring

theorem mul_mem (hz : z ∈ K) (hw : w ∈ K) : z * w ∈ K := by
  have h := hK.half_mem (hK.add_mem (hK.sq_mem (hK.add_mem hz hw))
    (hK.neg_mem (hK.add_mem (hK.sq_mem hz) (hK.sq_mem hw))))
  convert h using 1
  ring

/-- The auxiliary point over the segment, of height `√x`. -/
theorem sqrt_mul_I_mem {x : ℝ} (hx : 0 ≤ x) (hxK : (x : ℂ) ∈ K) : (√x : ℂ) * I ∈ K := by
  have h2 : (√x) ^ 2 = x := Real.sq_sqrt hx
  have main (x : ℝ) (hx : 0 ≤ x) (hxK : (x : ℂ) ∈ K) (h1 : x ≠ 1) : (√x : ℂ) * I ∈ K := by
    have h2 : (√x) ^ 2 = x := Real.sq_sqrt hx
    have hr : (((x + 1) / 2 : ℝ) : ℂ) ∈ K := by
      push_cast
      exact hK.half_mem (hK.add_mem hxK hK.one_mem)
    have hc : ((x - 1 : ℝ) : ℂ) ∈ K := by
      push_cast
      rw [sub_eq_add_neg]
      exact hK.add_mem hxK (hK.neg_mem hK.one_mem)
    have key (u : ℝ) (hu : u ^ 2 = ((x - 1) / 2) ^ 2) :
        ‖(⟨u, √x⟩ : ℂ)‖ = ‖(((x + 1) / 2 : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg (by linarith), ← sq_eq_sq₀ (norm_nonneg _) (by linarith),
        ← normSq_eq_norm_sq, normSq_apply]
      linear_combination hu + h2
    have hp : (⟨(x - 1) / 2, √x⟩ : ℂ) ∈ K := by
      refine hK.circle_mem hK.zero_mem hr hK.zero_mem hc hr hK.zero_mem ?_ ?_ ?_
      · exact (ofReal_ne_zero.2 (sub_ne_zero.2 h1)).symm
      · rw [dist_zero_right, dist_zero_right]
        exact key _ rfl
      · rw [dist_eq, dist_zero_right, ← key (-((x - 1) / 2)) (neg_sq _)]
        congr 1
        apply Complex.ext <;> simp
        ring
    convert hK.add_mem hp (hK.neg_mem (hK.half_mem hc)) using 1
    apply Complex.ext <;> simp
  by_cases h1 : x = 1
  · have h4 := main 4 (by norm_num) (by
      convert hK.natCast_mul_mem hK.one_mem 4 using 1
      norm_num) (by norm_num)
    have h5 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq zero_le_two
    convert hK.half_mem h4 using 1
    rw [h1, h5, Real.sqrt_one]
    push_cast
    ring
  · exact main x hx hxK h1

theorem I_mem : I ∈ K := by
  have h := hK.sqrt_mul_I_mem zero_le_one (by rw [ofReal_one]; exact hK.one_mem)
  rwa [Real.sqrt_one, ofReal_one, one_mul] at h

theorem sqrt_mem {x : ℝ} (hx : 0 ≤ x) (hxK : (x : ℂ) ∈ K) : (√x : ℂ) ∈ K := by
  convert hK.neg_mem (hK.mul_mem (hK.sqrt_mul_I_mem hx hxK) hK.I_mem) using 1
  linear_combination (√x : ℂ) * I_mul_I

/-- **The points of a set closed under the compass form a field.** -/
def subfield : Subfield ℂ where
  carrier := K
  zero_mem' := hK.zero_mem
  one_mem' := hK.one_mem
  add_mem' := hK.add_mem
  neg_mem' := hK.neg_mem
  mul_mem' := hK.mul_mem
  inv_mem' := fun _ ↦ hK.inv_mem

omit hK in
theorem mem_subfield (hK : CompassClosed K) : z ∈ hK.subfield ↔ z ∈ K := Iff.rfl

end CompassClosed

end MohrMascheroni
