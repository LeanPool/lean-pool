/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.Theorem
import Mathlib.Analysis.Complex.Norm
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Napoleon's problem: the centre of a circle with the compass alone

A circle is drawn and its centre is lost. Six circles find it.

1. About a point `A` of the circle draw a circle; it cuts the given one in `B` and `B'`.
2. The circles about `B` and `B'` through `A` meet again in `C`.
3. The circle about `C` through `A` cuts the first circle in `D` and `D'`.
4. The circles about `D` and `D'` through `A` meet again in the centre.

`eq_center` proves that this is so, and `exists_napoleon` that the circles do meet when the radius
of the first one is between a half and twice the radius of the given circle. `C` is the image of
the centre under the inversion in the first circle, and the last two steps invert it back.

The second problem of the name is to divide a circle, whose centre is given, into four equal arcs:
see `napoleon_square`.
-/

@[expose] public section

open Complex ComplexConjugate

namespace MohrMascheroni

/-- **The construction of the centre.** `Γ` is the circle about `O` through `A`, and the
construction uses only the points of `Γ`, not `O`. The record lists the six circles by the points
where they meet: the circle about `A` through `B`, the two about `B` and `B'` through `A`, the one
about `C` through `A`, and the two about `D` and `D'` through `A`. -/
structure NapoleonConstruction (O A B B' C D D' P : ℂ) : Prop where
  /-- `B` is on the given circle. -/
  dist_B : dist B O = dist A O
  /-- `B'` is on the given circle. -/
  dist_B' : dist B' O = dist A O
  /-- `B'` is on the circle about `A` through `B`. -/
  dist_B'_A : dist B' A = dist B A
  B_ne : B ≠ B'
  /-- `C` is on the circle about `B` through `A`. -/
  dist_C_B : dist C B = dist A B
  /-- `C` is on the circle about `B'` through `A`. -/
  dist_C_B' : dist C B' = dist A B'
  C_ne : C ≠ A
  /-- `D` is on the circle about `C` through `A`. -/
  dist_D_C : dist D C = dist A C
  /-- `D` is on the circle about `A` through `B`. -/
  dist_D_A : dist D A = dist B A
  /-- `D'` is on the circle about `C` through `A`. -/
  dist_D'_C : dist D' C = dist A C
  /-- `D'` is on the circle about `A` through `B`. -/
  dist_D'_A : dist D' A = dist B A
  D_ne : D ≠ D'
  /-- `P` is on the circle about `D` through `A`. -/
  dist_P_D : dist P D = dist A D
  /-- `P` is on the circle about `D'` through `A`. -/
  dist_P_D' : dist P D' = dist A D'
  P_ne : P ≠ A

/-- The square of a distance in coordinates. -/
theorem dist_eq_dist_iff (z w z' w' : ℂ) : dist z w = dist z' w' ↔
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = (z'.re - w'.re) ^ 2 + (z'.im - w'.im) ^ 2 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq, dist_eq, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, sq]

/-- Two circles that meet in two different points have no other common point. -/
theorem eq_or_eq_of_dist_eq {c c' p q z : ℂ} (hc : c ≠ c') (hpq : p ≠ q)
    (h1 : dist p c = dist q c) (h2 : dist p c' = dist q c') (h3 : dist z c = dist q c)
    (h4 : dist z c' = dist q c') : z = p ∨ z = q :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_real_complex hc hpq
    h1 rfl h3 h2 rfl h4

namespace NapoleonConstruction

variable {O A B B' C D D' P : ℂ}

/-- The given circle is not a point. -/
theorem center_ne (h : NapoleonConstruction O A B B' C D D' P) : O ≠ A := by
  rintro rfl
  have h1 := h.dist_B
  have h2 := h.dist_B'
  rw [dist_self, dist_eq_zero] at h1 h2
  exact h.B_ne (h1.trans h2.symm)

/-- In the frame of `A` the vector to `C` is a multiple `k` of the vector to the centre, and
`k r ^ 2 = R ^ 2`, where `r` is the radius of the given circle and `R` that of the first one: `C` is
the inverse of the centre in the first circle. -/
theorem exists_real (h : NapoleonConstruction O A B B' C D D' P) :
    ∃ k : ℝ, C - A = k * (O - A) ∧ k ≠ 0 ∧ k * dist O A ^ 2 = dist B A ^ 2 := by
  have hO : O - A ≠ 0 := sub_ne_zero.2 h.center_ne
  have h1 := (dist_eq_dist_iff _ _ _ _).1 h.dist_B
  have h2 := (dist_eq_dist_iff _ _ _ _).1 h.dist_B'
  have h3 := (dist_eq_dist_iff _ _ _ _).1 h.dist_B'_A
  have h4 := (dist_eq_dist_iff _ _ _ _).1 h.dist_C_B
  have h5 := (dist_eq_dist_iff _ _ _ _).1 h.dist_C_B'
  -- the segment from `B'` to `B` is orthogonal to the lines from `A` to `O` and to `C`
  have h6 : (B.re - B'.re) * (O.re - A.re) + (B.im - B'.im) * (O.im - A.im) = 0 := by
    linear_combination (h2 - h1 - h3) / 2
  have h7 : (B.re - B'.re) * (C.re - A.re) + (B.im - B'.im) * (C.im - A.im) = 0 := by
    linear_combination (h5 - h4) / 2
  have h8 : (O.re - A.re) * (C.im - A.im) = (O.im - A.im) * (C.re - A.re) := by
    by_cases h9 : B.re = B'.re
    · have h10 : B.im - B'.im ≠ 0 := fun h0 ↦ h.B_ne (Complex.ext h9 (sub_eq_zero.1 h0))
      refine mul_left_cancel₀ h10 ?_
      linear_combination (O.re - A.re) * h7 - (C.re - A.re) * h6
    · refine mul_left_cancel₀ (sub_ne_zero.2 h9) ?_
      linear_combination (C.im - A.im) * h6 - (O.im - A.im) * h7
  obtain ⟨k, hk⟩ := exists_real_mul_of_cross_eq_zero (v := C - A) hO (by
    apply Complex.ext
    · simp only [sub_re, mul_re, conj_re, conj_im, sub_im, zero_re]
      ring
    · simp only [sub_re, mul_im, conj_re, conj_im, sub_im, zero_im]
      linear_combination 2 * h8)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [ofReal_zero, zero_mul] at hk
    exact h.C_ne (sub_eq_zero.1 hk)
  refine ⟨k, hk, hk0, mul_left_cancel₀ hk0 ?_⟩
  have h9 := congrArg Complex.re hk
  have h10 := congrArg Complex.im hk
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul] at h9 h10
  rw [dist_eq, dist_eq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im]
  rw [eq_add_of_sub_eq h9, eq_add_of_sub_eq h10] at h4
  linear_combination h4 - k * h1

/-- The centre is as far from a common point `D` of the first circle and of the circle about `C` as
`A` is. -/
theorem dist_center {k : ℝ} (h1 : C - A = k * (O - A)) (hk : k ≠ 0)
    (h2 : k * dist O A ^ 2 = dist B A ^ 2) (h3 : dist D C = dist A C)
    (h4 : dist D A = dist B A) : dist O D = dist A D := by
  rw [← h4] at h2
  rw [dist_eq_dist_iff] at h3 ⊢
  have h9 := congrArg Complex.re h1
  have h10 := congrArg Complex.im h1
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul] at h9 h10
  rw [dist_eq, dist_eq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply] at h2
  simp only [sub_re, sub_im] at h2
  rw [eq_add_of_sub_eq h9, eq_add_of_sub_eq h10] at h3
  refine mul_left_cancel₀ hk ?_
  linear_combination h2 + h3

/-- **Six circles find the centre**: the last point of the construction is the centre of the given
circle. -/
theorem eq_center (h : NapoleonConstruction O A B B' C D D' P) : P = O := by
  obtain ⟨k, h1, hk, h2⟩ := h.exists_real
  exact (eq_or_eq_of_dist_eq h.D_ne h.center_ne
    (dist_center h1 hk h2 h.dist_D_C h.dist_D_A) (dist_center h1 hk h2 h.dist_D'_C h.dist_D'_A)
    h.dist_P_D h.dist_P_D').resolve_right h.P_ne

/-- The construction read as steps of the compass: the centre is constructed from the point `A` and
the two points `B` and `B'` where the first circle cuts the given one. -/
theorem compassConstructible (h : NapoleonConstruction O A B B' C D D' P) :
    CompassConstructible {A, B, B'} O := by
  have hA : CompassConstructible {A, B, B'} A := .given (by simp)
  have hB : CompassConstructible {A, B, B'} B := .given (by simp)
  have hB' : CompassConstructible {A, B, B'} B' := .given (by simp)
  have hC := hB.step hA hB' hA h.B_ne h.dist_C_B h.dist_C_B'
  have hD := hC.step hA hA hB h.C_ne h.dist_D_C h.dist_D_A
  have hD' := hC.step hA hA hB h.C_ne h.dist_D'_C h.dist_D'_A
  exact h.eq_center ▸ hD.step hA hD' hA h.D_ne h.dist_P_D h.dist_P_D'

/-- A similarity carries the construction to another circle. -/
theorem map (h : NapoleonConstruction O A B B' C D D' P) {u v : ℂ} (hv : v ≠ 0) :
    NapoleonConstruction (u + v * O) (u + v * A) (u + v * B) (u + v * B') (u + v * C) (u + v * D)
      (u + v * D') (u + v * P) := by
  have hd (z w : ℂ) : dist (u + v * z) (u + v * w) = ‖v‖ * dist z w := by
    rw [dist_eq, dist_eq, ← norm_mul]
    congr 1
    ring
  have hn {z w : ℂ} (hzw : z ≠ w) : u + v * z ≠ u + v * w :=
    fun h0 ↦ hzw (mul_left_cancel₀ hv (add_left_cancel h0))
  constructor
  case B_ne => exact hn h.B_ne
  case C_ne => exact hn h.C_ne
  case D_ne => exact hn h.D_ne
  case P_ne => exact hn h.P_ne
  all_goals simp only [hd]
  · rw [h.dist_B]
  · rw [h.dist_B']
  · rw [h.dist_B'_A]
  · rw [h.dist_C_B]
  · rw [h.dist_C_B']
  · rw [h.dist_D_C]
  · rw [h.dist_D_A]
  · rw [h.dist_D'_C]
  · rw [h.dist_D'_A]
  · rw [h.dist_P_D]
  · rw [h.dist_P_D']

/-- The construction on the circle about `1` through `0`, when the first circle has radius `√k`. -/
theorem unit {k y w : ℝ} (hk : k ≠ 0) (hy : y ^ 2 = k - k ^ 2 / 4) (hy0 : y ≠ 0)
    (hw : w ^ 2 = k - 1 / 4) (hw0 : w ≠ 0) :
    NapoleonConstruction 1 0 ⟨k / 2, y⟩ ⟨k / 2, -y⟩ k ⟨1 / 2, w⟩ ⟨1 / 2, -w⟩ 1 := by
  have hn {u v : ℝ} (hv : v ≠ 0) : (⟨u, v⟩ : ℂ) ≠ ⟨u, -v⟩ := by
    intro h0
    have h1 := congrArg Complex.im h0
    simp only at h1
    exact hv (by linarith)
  constructor
  case B_ne => exact hn hy0
  case C_ne => exact ofReal_ne_zero.2 hk
  case D_ne => exact hn hw0
  case P_ne => exact one_ne_zero
  all_goals
    rw [dist_eq_dist_iff]
    simp only [one_re, one_im, zero_re, zero_im, ofReal_re, ofReal_im]
  · linear_combination hy
  · linear_combination hy
  · ring
  · ring
  · ring
  · linear_combination hw
  · linear_combination hw - hy
  · linear_combination hw
  · linear_combination hw - hy
  · ring
  · ring

end NapoleonConstruction

/-- **The circles of the construction meet.** Let the first circle, about a point `A` of the given
one, have a radius `R` between a half and twice the radius of the given circle. Then all the points
of the construction exist. -/
theorem exists_napoleon {O A : ℂ} {R : ℝ} (h1 : dist O A < 2 * R) (h2 : R < 2 * dist O A) :
    ∃ B B' C D D' P : ℂ, dist B A = R ∧ NapoleonConstruction O A B B' C D D' P := by
  have hr : 0 < dist O A := by linarith [dist_nonneg (x := O) (y := A)]
  have hR : 0 < R := by linarith
  have hO : O - A ≠ 0 := sub_ne_zero.2 (dist_pos.1 hr)
  obtain ⟨q, hq⟩ : ∃ q, q = R / dist O A := ⟨_, rfl⟩
  have hq1 : 1 / 2 < q := by rw [hq, lt_div_iff₀ hr]; linarith
  have hq2 : q < 2 := by rw [hq, div_lt_iff₀ hr]; exact h2
  have hy : 0 < q ^ 2 - (q ^ 2) ^ 2 / 4 := by
    have h3 : 0 < q ^ 2 * ((2 - q) * (2 + q)) := by
      have : 0 < 2 - q := by linarith
      positivity
    linarith [h3, show q ^ 2 * ((2 - q) * (2 + q)) = 4 * (q ^ 2 - (q ^ 2) ^ 2 / 4) by ring]
  have hw : 0 < q ^ 2 - 1 / 4 := by nlinarith
  have h := (NapoleonConstruction.unit (k := q ^ 2) (by positivity) (Real.sq_sqrt hy.le)
    (Real.sqrt_pos.2 hy).ne' (Real.sq_sqrt hw.le) (Real.sqrt_pos.2 hw).ne').map (u := A) hO
  rw [mul_one, mul_zero, add_zero, add_sub_cancel] at h
  refine ⟨_, _, _, _, _, _, ?_, h⟩
  rw [dist_eq, add_sub_cancel_left, norm_mul, ← dist_eq, mul_comm,
    ← eq_div_iff hr.ne', ← hq,
    ← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← normSq_eq_norm_sq, normSq_apply]
  linear_combination Real.sq_sqrt hy.le

/-! ### The circle through three points -/

/-- The centre of a circle is constructed with the compass alone from any three points of the
circle. -/
theorem CompassConstructible.center {S : Set ℂ} {a b c o : ℂ} (ha : CompassConstructible S a)
    (hb : CompassConstructible S b) (hc : CompassConstructible S c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h1 : dist a o = dist b o) (h2 : dist a o = dist c o) :
    CompassConstructible S o := by
  have hK := compassClosed_frame hab ha hb
  have hF := hK.isEuclideanSubfield
  have hu : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rw [← coordinate_mem_frame hab] at hc ⊢
  have h3 : dist ((a - a) / (b - a)) ((o - a) / (b - a)) =
      dist ((b - a) / (b - a)) ((o - a) / (b - a)) := by
    rw [dist_coordinate, dist_coordinate, h1]
  have h4 : dist ((a - a) / (b - a)) ((o - a) / (b - a)) =
      dist ((c - a) / (b - a)) ((o - a) / (b - a)) := by
    rw [dist_coordinate, dist_coordinate, h2]
  have h5 : (c - a) / (b - a) ≠ 0 := div_ne_zero (sub_ne_zero.2 hac.symm) hu
  have h6 : (c - a) / (b - a) ≠ 1 := fun h ↦
    hbc (sub_left_injective ((div_eq_one_iff_eq hu).1 h)).symm
  rw [sub_self, zero_div] at h3 h4
  rw [div_self hu] at h3
  generalize (c - a) / (b - a) = w at *
  generalize (o - a) / (b - a) = z at *
  rw [dist_eq_dist_iff] at h3 h4
  simp only [zero_re, zero_im, one_re, one_im] at h3 h4
  have h7 : z.re = 1 / 2 := by linear_combination h3 / 2
  have h8 : w.im ≠ 0 := by
    intro h0
    rw [h0, h7] at h4
    have h9 : w.re * (w.re - 1) = 0 := by linear_combination -h4
    rcases mul_eq_zero.1 h9 with h | h
    · exact h5 (Complex.ext h h0)
    · exact h6 (Complex.ext (sub_eq_zero.1 h) h0)
  have h9 : z.im = (normSq w - w.re) / (2 * w.im) := by
    rw [normSq_apply]
    field_simp
    rw [h7] at h4
    linear_combination h4
  have hre := hF.re_mem hc
  have him := hF.im_mem hc
  rw [← re_add_im z, h7, h9]
  push_cast
  have h10 : (2 : ℂ) ∈ hK.subfield := by exact_mod_cast natCast_mem hK.subfield 2
  exact hK.subfield.add_mem (hK.subfield.div_mem hK.subfield.one_mem h10) (hK.subfield.mul_mem
    (hK.subfield.div_mem (hK.subfield.sub_mem (hF.normSq_mem hc) hre)
      (hK.subfield.mul_mem h10 him)) hF.I_mem)

/-! ### The circle divided into four equal arcs -/

/-- **Napoleon's problem of the four arcs.** On the circle about `O` through `A`, the opening of the
compass at the radius marks `B`, `C` and `D` in turn. The circles about `A` through `C` and about
`D` through `B` meet in `E`, and the opening `OE` marks from `A` the points `F` of the circle that
are the vertices, with `A` and `D`, of an inscribed square. -/
theorem napoleon_square {O A B C D E F : ℂ} (hA : A ≠ O) (hB : dist B O = dist A O)
    (hBA : dist B A = dist O A) (hC : dist C O = dist A O) (hCB : dist C B = dist O B)
    (hCA : C ≠ A) (hD : dist D O = dist A O) (hDC : dist D C = dist O C) (hDB : D ≠ B)
    (hEA : dist E A = dist C A) (hED : dist E D = dist B D) (hF : dist F O = dist A O)
    (hFA : dist F A = dist E O) :
    D - O = -(A - O) ∧ (F - O = I * (A - O) ∨ F - O = -(I * (A - O))) := by
  have hr : 0 < (A.re - O.re) ^ 2 + (A.im - O.im) ^ 2 := by
    have h := normSq_pos.2 (sub_ne_zero.2 hA)
    rw [normSq_apply] at h
    simpa only [sub_re, sub_im, sq] using h
  have hBO : B ≠ O := by
    rintro rfl
    rw [dist_self] at hB
    exact hA (dist_eq_zero.1 hB.symm)
  rw [dist_eq_dist_iff] at hB hBA
  have hC' : C = O + (B - A) := by
    refine (eq_or_eq_of_dist_eq hBO.symm (fun h ↦ ?_) ?_ ?_ hC ?_).resolve_right hCA
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [add_re, add_im, sub_re, sub_im] at h1 h2
      rw [show B.re = 2 * A.re - O.re by linear_combination h1,
        show B.im = 2 * A.im - O.im by linear_combination h2] at hB
      linarith
    · rw [dist_eq_dist_iff]
      simp only [add_re, add_im, sub_re, sub_im]
      linear_combination hBA
    · rw [dist_eq_dist_iff]
      simp only [add_re, add_im, sub_re, sub_im]
      linear_combination -hBA
    · rw [hCB, dist_eq_dist_iff]
      linear_combination hB - hBA
  subst hC'
  have hD' : D = O - (A - O) := by
    refine (eq_or_eq_of_dist_eq (c := O) (c' := O + (B - A)) ?_ (fun h ↦ ?_) ?_ ?_ ?_ ?_
      ).resolve_right hDB
    · intro h
      have h1 : B = A := by linear_combination -h
      rw [h1] at hBA
      linarith
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [sub_re, sub_im] at h1 h2
      rw [← h1, ← h2] at hBA
      linarith
    · rw [dist_eq_dist_iff]
      simp only [sub_re, sub_im]
      linear_combination -hB
    · rw [dist_eq_dist_iff]
      simp only [add_re, add_im, sub_re, sub_im]
      linear_combination hB
    · rw [hD, dist_eq_dist_iff]
      linear_combination -hB
    · rw [hDC, dist_eq_dist_iff]
      simp only [add_re, add_im, sub_re, sub_im]
      linear_combination hBA
  subst hD'
  refine ⟨by ring, ?_⟩
  rw [dist_eq_dist_iff] at hEA hED hFA
  simp only [add_re, add_im, sub_re, sub_im] at hEA hED
  have key : (F.re - A.re) ^ 2 + (F.im - A.im) ^ 2 =
      2 * ((A.re - O.re) ^ 2 + (A.im - O.im) ^ 2) := by
    linear_combination hFA + (hEA + hED + hB + hBA) / 2
  have h := eq_or_eq_of_dist_eq (c := O) (c' := A) (p := O + I * (A - O)) (q := O - I * (A - O))
    (z := F) hA.symm (fun h ↦ ?_) ?_ ?_ ?_ ?_
  · refine h.imp (fun h ↦ ?_) (fun h ↦ ?_)
    · rw [h]; ring
    · rw [h]; ring
  · have h1 : I * (A - O) = 0 := by linear_combination h / 2
    exact (mul_ne_zero I_ne_zero (sub_ne_zero.2 hA)) h1
  · rw [dist_eq_dist_iff]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    ring
  · rw [dist_eq_dist_iff]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    ring
  · rw [hF, dist_eq_dist_iff]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    ring
  · rw [dist_eq_dist_iff]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    linear_combination key

/-- The vertices of the square inscribed in the circle about `O` through `A` are constructed with
the compass alone. -/
theorem CompassConstructible.square {S : Set ℂ} {O A : ℂ} (hO : CompassConstructible S O)
    (hA : CompassConstructible S A) : CompassConstructible S (O + (A - O) * I) := by
  by_cases h : O = A
  · simpa [h] using hA
  · exact (compassClosed_frame h hO hA).I_mem

end MohrMascheroni
