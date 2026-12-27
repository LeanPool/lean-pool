/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.DistanceGeometry.UnitCirclePoints
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# A triangle from its circumcenter, its orthocenter and its incenter

L. Euler ("Solutio facilis problematum quorundam geometricorum difficillimorum", E325, Novi
commentarii academiae scientiarum Petropolitanae 11 (1767), 103-123) asks for the triangle whose
circumcenter `O`, orthocenter `H` and incenter `I` are given by their distances. In § 31 he finds
the conditions `2 HI² + IO² < HO² < 2 HI² + 2 IO²`, and adds a third one, which is wrong.

## Main results

* `DistanceGeometry.exists_triangle_circumcenter_orthocenter_incenter_iff`: in a Euclidean plane,
  for `H ≠ O`, a triangle exists if and only if the first two conditions hold.
* `DistanceGeometry.range_points_eq_of_centers_eq`: it is unique.
* `DistanceGeometry.exists_triangle_iff_mem_orthocentroidal`: the same condition as a place for `I`,
  the inside of the circle on the diameter from the centroid to the orthocenter, without the
  nine-point center. This is the theorem of A. P. Guinand ("Euler lines, tritangent centers, and
  their triangles", Amer. Math. Monthly 91 (1984), 290-300) with its converse; A. Várilly
  ("Location of incenters and Fermat points in variable triangles", Math. Mag. 74 (2001), 123-129)
  shows by another way that every such point is taken once.

## The proof

In the complex plane the vertices are `O + Ra²`, `O + Rb²`, `O + Rc²` with `a`, `b`, `c` of modulus
one. The signs can be chosen so that `‖a + b + c‖ < 1`, and then the incenter is
`O - R(ab + bc + ca)`. With `D = H + O - 2I` this gives `R(a + b + c)² = D` and `R = IO²/‖D‖`, so
that `a`, `b`, `c` are the roots of a cubic that `DistanceGeometry.exists_unit_roots` solves. The
two conditions say that `0 < ‖D‖ < IO`.
-/

@[expose] public section

open Complex ComplexConjugate Affine RealInnerProductSpace

namespace DistanceGeometry

/-! ### The centers of a triangle -/

/-- The incenter, with the sides for weights. -/
theorem dist_mul_incenter_eq (T : Triangle ℝ ℂ) :
    let x := dist (T.points 1) (T.points 2)
    let y := dist (T.points 2) (T.points 0)
    let z := dist (T.points 0) (T.points 1)
    ((x + y + z : ℝ) : ℂ) * T.incenter = x * T.points 0 + y * T.points 1 + z * T.points 2 := by
  intro x y z
  have h0 := T.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide)
    (by decide)
  have h2 := T.height_eq_sin_mul_dist (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide)
    (by decide)
  have h0' := T.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide)
    (by decide)
  have h1 := T.height_eq_sin_mul_dist (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide)
    (by decide)
  rw [EuclideanGeometry.angle_comm, dist_comm (T.points 2)] at h2
  rw [EuclideanGeometry.angle_comm] at h1
  rw [dist_comm] at h0'
  have p0 := T.height_pos 0
  have p1 := T.height_pos 1
  have p2 := T.height_pos 2
  have hx : 0 < x := dist_pos.2 (T.independent.injective.ne (by decide))
  have e2 : z * T.height 2 = x * T.height 0 := by rw [h0, h2]; ring
  have e1 : y * T.height 1 = x * T.height 0 := by rw [h0', h1]; ring
  set S := x * T.height 0 with hS
  have hS0 : 0 < S := by positivity
  have w0 : (T.height 0)⁻¹ = x / S := by rw [hS]; field_simp
  have hy : 0 < y := dist_pos.2 (T.independent.injective.ne (by decide))
  have hz : 0 < z := dist_pos.2 (T.independent.injective.ne (by decide))
  have w1 : (T.height 1)⁻¹ = y / S := by rw [← e1, div_mul_cancel_left₀ hy.ne']
  have w2 : (T.height 2)⁻¹ = z / S := by rw [← e2, div_mul_cancel_left₀ hz.ne']
  have hW : ∑ i, T.excenterWeightsUnnorm ∅ i = (x + y + z) / S := by
    refine (Fin.sum_univ_three _).trans ?_
    simp only [Simplex.excenterWeightsUnnorm_empty_apply, w0, w1, w2]
    ring
  have hL : x + y + z ≠ 0 := by positivity
  have hw (i : Fin 3) : (x + y + z) * T.excenterWeights ∅ i = S * (T.height i)⁻¹ := by
    rw [Simplex.excenterWeights, Pi.smul_apply, hW, Simplex.excenterWeightsUnnorm_empty_apply,
      smul_eq_mul]
    field_simp
  have hc := (T.incenter_eq_affineCombination.trans
    (Finset.affineCombination_eq_linear_combination _ _ _
      T.excenterExists_empty.sum_excenterWeights_eq_one)).trans (Fin.sum_univ_three _)
  rw [hc]
  have q0 := congrArg ((↑) : ℝ → ℂ) (hw 0)
  have q1 := congrArg ((↑) : ℝ → ℂ) (hw 1)
  have q2 := congrArg ((↑) : ℝ → ℂ) (hw 2)
  rw [w0, mul_div_cancel₀ _ hS0.ne'] at q0
  rw [w1, mul_div_cancel₀ _ hS0.ne'] at q1
  rw [w2, mul_div_cancel₀ _ hS0.ne'] at q2
  simp only [real_smul]
  push_cast at q0 q1 q2 ⊢
  linear_combination T.points 0 * q0 + T.points 1 * q1 + T.points 2 * q2

/-- The three centers of the triangle with the corners `O + Ra²`, `O + Rb²`, `O + Rc²`. -/
theorem centers_eq_of_unit_points {T : Triangle ℝ ℂ} {O a b c : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h0 : T.points 0 = O + R * a ^ 2)
    (h1 : T.points 1 = O + R * b ^ 2) (h2 : T.points 2 = O + R * c ^ 2) (hs : ‖a + b + c‖ < 1) :
    T.circumcenter = O ∧ T.orthocenter = O + R * (a ^ 2 + b ^ 2 + c ^ 2) ∧
      T.incenter = O - R * (a * b + b * c + c * a) := by
  have hO : O = T.circumcenter := by
    refine T.eq_circumcenter_of_dist_eq (r := R) ?_ fun i ↦ ?_
    · rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
      trivial
    · fin_cases i <;> simp [h0, h1, h2, ha, hb, hc, abs_of_pos hR]
  refine ⟨hO.symm, ?_, ?_⟩
  · have := T.orthocenter_vsub_circumcenter_eq_sum_vsub.trans (Fin.sum_univ_three _)
    simp only [vsub_eq_sub, h0, h1, h2, ← hO] at this
    linear_combination this
  · obtain ⟨p1, p2⟩ := (chordSine_mul_pos_iff ha hb hc).2 hs
    have hd {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        dist (O + R * u ^ 2) (O + R * v ^ 2) = 2 * R * |chordSine u v| := by
      rw [dist_eq, show O + R * u ^ 2 - (O + R * v ^ 2) = R * (u ^ 2 - v ^ 2) by ring, norm_mul,
        norm_sq_sub_sq_eq_chordSine hu hv, norm_real, Real.norm_of_nonneg hR.le]
      ring
    have h := dist_mul_incenter_eq T
    simp only [h0, h1, h2, hd ha hb, hd hb hc, hd hc ha] at h
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, ε ≠ 0 ∧
        |chordSine a b| = ε * chordSine a b ∧ |chordSine b c| = ε * chordSine b c ∧
        |chordSine c a| = ε * chordSine c a := by
      rcases lt_or_gt_of_ne (show chordSine b c ≠ 0 by rintro h; simp [h] at p1) with h | h
      · have h3 : chordSine a b < 0 := by nlinarith
        have h4 : chordSine c a < 0 := by nlinarith
        exact ⟨-1, by simp, by simp [abs_of_neg h3], by simp [abs_of_neg h],
          by simp [abs_of_neg h4]⟩
      · have h3 : 0 < chordSine a b := pos_of_mul_pos_left p1 h.le
        have h4 : 0 < chordSine c a := pos_of_mul_pos_right p2 h.le
        exact ⟨1, by simp, by simp [abs_of_pos h3], by simp [abs_of_pos h], by simp [abs_of_pos h4]⟩
    have hpos : 0 < |chordSine b c| + |chordSine c a| + |chordSine a b| := by
      have : 0 < |chordSine b c| := abs_pos.2 (by rintro h; simp [h] at p1)
      positivity
    have hW : ((2 * R * |chordSine b c| + 2 * R * |chordSine c a| + 2 * R * |chordSine a b| : ℝ) :
        ℂ) ≠ 0 := by
      rw [ofReal_ne_zero, ← mul_add, ← mul_add]; positivity
    apply mul_left_cancel₀ hW
    rw [h, e1, e2, e3]
    have k1 := sq_sub_sq_eq_chordSine hb hc
    have k2 := sq_sub_sq_eq_chordSine hc ha
    have k3 := sq_sub_sq_eq_chordSine ha hb
    have a0 : a ≠ 0 := by rintro rfl; simp at ha
    have b0 : b ≠ 0 := by rintro rfl; simp at hb
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have m1 : (chordSine b c : ℂ) = (b ^ 2 - c ^ 2) / (b * c * (2 * Complex.I)) := by
      rw [k1]; field_simp
    have m2 : (chordSine c a : ℂ) = (c ^ 2 - a ^ 2) / (c * a * (2 * Complex.I)) := by
      rw [k2]; field_simp
    have m3 : (chordSine a b : ℂ) = (a ^ 2 - b ^ 2) / (a * b * (2 * Complex.I)) := by
      rw [k3]; field_simp
    push_cast
    rw [m1, m2, m3]
    field_simp
    ring

/-- Every triangle has this form. -/
theorem exists_unit_points (T : Triangle ℝ ℂ) : ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
    T.points 0 = T.circumcenter + T.circumradius * a ^ 2 ∧
    T.points 1 = T.circumcenter + T.circumradius * b ^ 2 ∧
    T.points 2 = T.circumcenter + T.circumradius * c ^ 2 ∧ ‖a + b + c‖ < 1 := by
  have hR := T.circumradius_pos
  have hex (i : Fin 3) : ∃ a : ℂ, ‖a‖ = 1 ∧
      T.points i = T.circumcenter + T.circumradius * a ^ 2 := by
    obtain ⟨a, ha⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((T.points i - T.circumcenter) / T.circumradius) two_pos
    have hR' : (T.circumradius : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    refine ⟨a, ?_, by rw [ha]; field_simp; ring⟩
    have h := T.dist_circumcenter_eq_circumradius i
    rw [dist_eq] at h
    have h1 : ‖a‖ ^ 2 = 1 := by
      rw [← norm_pow, ha, norm_div, h, norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h1
  obtain ⟨a, ha, h0⟩ := hex 0
  obtain ⟨b, hb, h1⟩ := hex 1
  obtain ⟨c, hc, h2⟩ := hex 2
  have hne {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {i j : Fin 3} (hij : i ≠ j)
      (hi : T.points i = T.circumcenter + T.circumradius * u ^ 2)
      (hj : T.points j = T.circumcenter + T.circumradius * v ^ 2) : chordSine u v ≠ 0 := fun h ↦ by
    refine hij (T.independent.injective ?_)
    have := sq_sub_sq_eq_chordSine hu hv
    rw [h, ofReal_zero] at this
    rw [hi, hj]; linear_combination (T.circumradius : ℂ) * this
  have n1 := hne ha hb (by decide) h0 h1
  have n2 := hne hb hc (by decide) h1 h2
  have n3 := hne hc ha (by decide) h2 h0
  have neg_l (u v : ℂ) : chordSine (-u) v = -chordSine u v := by simp [chordSine]
  have neg_r (u v : ℂ) : chordSine u (-v) = -chordSine u v := by simp [chordSine]
  rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with p | p <;>
    rcases lt_or_gt_of_ne (mul_ne_zero n2 n3) with q | q
  · refine ⟨-a, b, c, by simpa, hb, hc, by simpa, h1, h2, ?_⟩
    rw [← chordSine_mul_pos_iff (by simpa) hb hc, neg_l, neg_r]
    constructor <;> linarith
  · refine ⟨a, b, -c, ha, hb, by simpa, h0, h1, by simpa, ?_⟩
    rw [← chordSine_mul_pos_iff ha hb (by simpa), neg_l, neg_r]
    constructor <;> linarith
  · refine ⟨a, -b, c, ha, by simpa, hc, h0, by simpa, h2, ?_⟩
    rw [← chordSine_mul_pos_iff ha (by simpa) hc, neg_l, neg_r]
    constructor <;> linarith
  · exact ⟨a, b, c, ha, hb, hc, h0, h1, h2, (chordSine_mul_pos_iff ha hb hc).1 ⟨p, q⟩⟩

/-- The three points `O + Ra²`, `O + Rb²`, `O + Rc²` are the corners of a triangle. -/
theorem exists_triangle_of_unit_points (O : ℂ) {R : ℝ} (hR : 0 < R) {a b c : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hs : ‖a + b + c‖ < 1) :
    ∃ T : Triangle ℝ ℂ, T.points 0 = O + R * a ^ 2 ∧
      T.points 1 = O + R * b ^ 2 ∧ T.points 2 = O + R * c ^ 2 := by
  obtain ⟨p1, p2⟩ := (chordSine_mul_pos_iff ha hb hc).2 hs
  have R0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hne {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : chordSine u v ≠ 0) :
      O + R * u ^ 2 ≠ O + R * v ^ 2 := by
    intro h3
    have h4 : u ^ 2 - v ^ 2 = 0 := by
      apply mul_left_cancel₀ R0; linear_combination h3
    have h5 := norm_sq_sub_sq_eq_chordSine hu hv
    rw [h4, norm_zero] at h5
    exact h (abs_eq_zero.1 (by linarith))
  have n1 := hne ha hb (left_ne_zero_of_mul p1.ne')
  have n2 := hne hb hc (right_ne_zero_of_mul p1.ne')
  have n3 := hne hc ha (right_ne_zero_of_mul p2.ne')
  have hd {u : ℂ} (hu : ‖u‖ = 1) : dist (O + R * u ^ 2) O = R := by
    simp [hu, abs_of_pos hR]
  have hcos : EuclideanGeometry.Cospherical
      ({O + R * a ^ 2, O + R * b ^ 2, O + R * c ^ 2} : Set ℂ) :=
    ⟨O, R, by rintro _ (rfl | rfl | rfl); exacts [hd ha, hd hb, hd hc]⟩
  exact ⟨⟨_, hcos.affineIndependent_of_ne n1 n3.symm n2⟩, rfl, rfl, rfl⟩

/-! ### Euler's triangle determination problem -/

/-- Euler's two conditions, with `D = H + O − 2I`: they are `0 < ‖D‖ < IO`. -/
theorem dist_conditions_iff_norm (O H I : ℂ) :
    (2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
      dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2) ↔
      ‖H + O - 2 * I‖ < ‖I - O‖ ∧ H + O - 2 * I ≠ 0 := by
  have h1 : ‖H + O - 2 * I‖ < ‖I - O‖ ↔ ‖H + O - 2 * I‖ ^ 2 < ‖I - O‖ ^ 2 :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm
  have h2 : H + O - 2 * I ≠ 0 ↔ 0 < ‖H + O - 2 * I‖ ^ 2 := by
    rw [← norm_pos_iff, sq_pos_iff, norm_pos_iff, norm_ne_zero_iff]
  rw [h1, h2]
  simp only [dist_eq, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
    mul_im, re_ofNat, im_ofNat]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- For `a`, `b`, `c` of modulus one, `ab + bc + ca` is `abc` times the conjugate of the sum. -/
theorem pairwise_mul_sum_eq {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    a * b + b * c + c * a = a * b * c * conj (a + b + c) := by
  simp only [map_add]
  linear_combination (-b * c) * mul_conj_eq_one ha - a * c * mul_conj_eq_one hb -
    a * b * mul_conj_eq_one hc

/-- For `a`, `b`, `c` of modulus one, `ab + bc + ca` and `a + b + c` have the same modulus. -/
theorem norm_pairwise_mul_sum {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a * b + b * c + c * a‖ = ‖a + b + c‖ := by
  rw [pairwise_mul_sum_eq ha hb hc]; simp [ha, hb, hc, -map_add]

/-- **Euler's problem has a solution exactly when his first two conditions hold**: there is a
triangle with the circumcenter `O`, the orthocenter `H` and the incenter `I`. The plane is `ℂ`. The
third condition of § 31 is not needed. -/
theorem exists_triangle_complex_iff {O H I : ℂ} (hne : H ≠ O) :
    (∃ T : Triangle ℝ ℂ, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
        dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2 := by
  rw [dist_conditions_iff_norm]
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, hs⟩ := exists_unit_points T
    have hR := T.circumradius_pos
    obtain ⟨-, eH, eI⟩ := centers_eq_of_unit_points hR ha hb hc h0 h1 h2 hs
    have hD : T.orthocenter + T.circumcenter - 2 * T.incenter =
        T.circumradius * (a + b + c) ^ 2 := by rw [eH, eI]; ring
    have hJ : ‖T.incenter - T.circumcenter‖ = T.circumradius * ‖a + b + c‖ := by
      rw [← norm_pairwise_mul_sum ha hb hc, eI, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
        Real.norm_of_nonneg hR.le]
    have h3 : a + b + c ≠ 0 := by
      intro h3
      have h4 := norm_pairwise_mul_sum ha hb hc
      rw [h3, norm_zero, norm_eq_zero] at h4
      apply hne
      rw [eH]
      linear_combination (T.circumradius : ℂ) * ((a + b + c) * h3 - 2 * h4)
    have h5 : 0 < ‖a + b + c‖ := norm_pos_iff.2 h3
    refine ⟨?_, by rw [hD]; exact mul_ne_zero (ofReal_ne_zero.2 hR.ne') (pow_ne_zero 2 h3)⟩
    rw [hJ, hD, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR.le]
    nlinarith [mul_pos hR h5]
  · rintro ⟨h1, h2⟩
    set D := H + O - 2 * I with hD
    set J := I - O with hJ
    have d0 : 0 < ‖D‖ := norm_pos_iff.2 h2
    have j0 : 0 < ‖J‖ := d0.trans h1
    obtain ⟨R, hR⟩ : ∃ R, R = ‖J‖ ^ 2 / ‖D‖ := ⟨_, rfl⟩
    have R0 : 0 < R := by rw [hR]; positivity
    have R0' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 R0.ne'
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (D / R) two_pos
    have nσ : ‖σ‖ = ‖D‖ / ‖J‖ := by
      rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, ← norm_pow, hσ, norm_div,
        norm_real, Real.norm_of_nonneg R0.le, hR]
      field_simp
    have σ1 : ‖σ‖ < 1 := by rw [nσ, div_lt_one j0]; exact h1
    have σ0 : conj σ ≠ 0 := by
      rw [ne_eq, map_eq_zero, ← norm_eq_zero, nσ]; positivity
    have hw : ‖-J / R / conj σ‖ = 1 := by
      rw [norm_div, norm_div, norm_neg, norm_conj, nσ, norm_real, Real.norm_of_nonneg R0.le, hR]
      field_simp
    obtain ⟨a, b, c, ha, hb, hc, e1, e2, -⟩ := exists_unit_roots σ1 hw
    rw [div_mul_cancel₀ _ σ0] at e2
    have hs : ‖a + b + c‖ < 1 := by rwa [e1]
    obtain ⟨T, t0, t1, t2⟩ := exists_triangle_of_unit_points O R0 ha hb hc hs
    obtain ⟨g1, g2, g3⟩ := centers_eq_of_unit_points R0 ha hb hc t0 t1 t2 hs
    refine ⟨T, g1, ?_, ?_⟩
    · rw [g2, show a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b + b * c + c * a) by ring,
        e1, e2, hσ]
      field_simp
      rw [hD, hJ]; ring
    · rw [g3, e2]
      field_simp
      rw [hJ]; ring

/-- **There is only one**: two triangles with the same three centers, `O` and `H` being different,
have the same corners. -/
theorem range_points_eq_complex {T T' : Triangle ℝ ℂ} (hne : T.orthocenter ≠ T.circumcenter)
    (hO : T'.circumcenter = T.circumcenter) (hH : T'.orthocenter = T.orthocenter)
    (hI : T'.incenter = T.incenter) : Set.range T'.points = Set.range T.points := by
  suffices key : ∀ {T T' : Triangle ℝ ℂ}, T.orthocenter ≠ T.circumcenter →
      T'.circumcenter = T.circumcenter → T'.orthocenter = T.orthocenter →
      T'.incenter = T.incenter → Set.range T'.points ⊆ Set.range T.points from
    (key hne hO hH hI).antisymm (key (by rwa [hO, hH]) hO.symm hH.symm hI.symm)
  clear * -
  intro T T' hne hO hH hI
  obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, hs⟩ := exists_unit_points T
  obtain ⟨a', b', c', ha', hb', hc', h0', h1', h2', hs'⟩ := exists_unit_points T'
  have hR := T.circumradius_pos
  have hR' := T'.circumradius_pos
  obtain ⟨-, eH, eI⟩ := centers_eq_of_unit_points hR ha hb hc h0 h1 h2 hs
  obtain ⟨-, eH', eI'⟩ := centers_eq_of_unit_points hR' ha' hb' hc' h0' h1' h2' hs'
  rw [hO, hH] at eH'
  rw [hO, hI] at eI'
  rw [hO] at h0' h1' h2'
  generalize T.circumradius = R at *
  generalize T'.circumradius = R' at *
  have np := norm_pairwise_mul_sum ha hb hc
  have np' := norm_pairwise_mul_sum ha' hb' hc'
  have k1 : (R : ℂ) * (a + b + c) ^ 2 = R' * (a' + b' + c') ^ 2 := by
    linear_combination eH' - eH - 2 * (eI' - eI)
  have k2 : (R : ℂ) * (a * b + b * c + c * a) = R' * (a' * b' + b' * c' + c' * a') := by
    linear_combination eI - eI'
  have n1 := congrArg norm k1
  have n2 := congrArg norm k2
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg hR'.le] at n1 n2
  rw [np, np'] at n2
  have s0 : a + b + c ≠ 0 := by
    intro h3
    rw [h3, norm_zero, norm_eq_zero] at np
    apply hne
    rw [eH]
    linear_combination (R : ℂ) * ((a + b + c) * h3 - 2 * np)
  have s1 : 0 < ‖a + b + c‖ := norm_pos_iff.2 s0
  have hss : ‖a + b + c‖ = ‖a' + b' + c'‖ := by
    have : 0 < R * ‖a + b + c‖ := by positivity
    apply mul_left_cancel₀ this.ne'
    calc R * ‖a + b + c‖ * ‖a + b + c‖ = R' * ‖a' + b' + c'‖ ^ 2 := by rw [← n1]; ring
      _ = R * ‖a + b + c‖ * ‖a' + b' + c'‖ := by rw [n2]; ring
  have hRR : R = R' := by
    rw [← hss] at n2; exact mul_right_cancel₀ s1.ne' n2
  subst hRR
  have R0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have k3 := mul_left_cancel₀ R0 k1
  have k4 := mul_left_cancel₀ R0 k2
  obtain ⟨ε, hε, k5⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ a' + b' + c' = ε * (a + b + c) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k3 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  have k6 : a' * b' * c' = ε * (a * b * c) := by
    have h3 := pairwise_mul_sum_eq ha hb hc
    have h4 := pairwise_mul_sum_eq ha' hb' hc'
    rw [← k4, h3, k5, map_mul, hεc] at h4
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 s0)
    linear_combination (-ε) * h4 - a' * b' * c' * conj (a + b + c) * hε2
  have hroot (z : ℂ) (hz : (z - a') * (z - b') * (z - c') = 0) :
      z ^ 2 = a ^ 2 ∨ z ^ 2 = b ^ 2 ∨ z ^ 2 = c ^ 2 := by
    have h3 : (ε * z - a) * (ε * z - b) * (ε * z - c) = 0 := by
      have : ε ^ 3 = ε := by linear_combination ε * hε2
      linear_combination ε * hz + z ^ 3 * this + ε * z ^ 2 * k5 + ε * z * k4 + ε * k6 +
        (a * b * c) * hε2
    have h4 {u : ℂ} (h : ε * z - u = 0) : z ^ 2 = u ^ 2 := by
      linear_combination (ε * z + u) * h - z ^ 2 * hε2
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (h4 h)
      · exact Or.inr (Or.inl (h4 h))
    · exact Or.inr (Or.inr (h4 h))
  have hin {z : ℂ} (hz : (z - a') * (z - b') * (z - c') = 0) :
      T.circumcenter + R * z ^ 2 ∈ Set.range T.points := by
    rcases hroot z hz with h | h | h
    · exact ⟨0, by rw [h0, h]⟩
    · exact ⟨1, by rw [h1, h]⟩
    · exact ⟨2, by rw [h2, h]⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa only [Fin.zero_eta, h0'] using hin (z := a') (by ring)
  · simpa only [Fin.mk_one, h1'] using hin (z := b') (by ring)
  · simpa only [Fin.reduceFinMk, h2'] using hin (z := c') (by ring)

/-! ### Every Euclidean plane -/

section Plane

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A Euclidean plane is the complex plane, up to an isometry. -/
theorem exists_complex_affineIsometryEquiv (hV : Module.finrank ℝ V = 2) (O : P) :
    Nonempty (ℂ ≃ᵃⁱ[ℝ] P) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  exact ⟨(Complex.orthonormalBasisOneI.equiv ((stdOrthonormalBasis ℝ V).reindex (finCongr hV))
    (Equiv.refl _)).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ O)⟩

/-- An affine isometry sends the orthocenter of a triangle to that of its image. -/
theorem orthocenter_map {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [MetricSpace P₁] [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (T : Triangle ℝ P₁) (f : P₁ →ᵃⁱ[ℝ] P₂) :
    Triangle.orthocenter (T.map f.toAffineMap f.injective) = f T.orthocenter :=
  T.mongePoint_map f

/-- **Euler's triangle determination problem.** In a Euclidean plane let `O` and `H` be different
points. There is a triangle with the circumcenter `O`, the orthocenter `H` and the incenter `I` if
and only if `2 HI² + IO² < HO² < 2 HI² + 2 IO²`. -/
theorem exists_triangle_circumcenter_orthocenter_incenter_iff (hV : Module.finrank ℝ V = 2)
    {O H I : P} (hne : H ≠ O) :
    (∃ T : Triangle ℝ P, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
        dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2 := by
  obtain ⟨e⟩ := exists_complex_affineIsometryEquiv hV O
  have h := exists_triangle_complex_iff (O := e.symm O) (H := e.symm H) (I := e.symm I)
    (e.symm.injective.ne hne)
  simp only [AffineIsometryEquiv.dist_map] at h
  rw [← h]
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    exact ⟨T.map e.symm.toAffineIsometry.toAffineMap e.symm.injective,
      T.circumcenter_map e.symm.toAffineIsometry, orthocenter_map T e.symm.toAffineIsometry,
      T.incenter_map e.symm.toAffineIsometry⟩
  · rintro ⟨T, h1, h2, h3⟩
    refine ⟨T.map e.toAffineIsometry.toAffineMap e.injective,
      (T.circumcenter_map e.toAffineIsometry).trans ?_,
      (orthocenter_map T e.toAffineIsometry).trans ?_,
      (T.incenter_map e.toAffineIsometry).trans ?_⟩
    · rw [h1]; exact e.apply_symm_apply O
    · rw [h2]; exact e.apply_symm_apply H
    · rw [h3]; exact e.apply_symm_apply I

/-- **The triangle is unique.** In a Euclidean plane, two triangles with the same circumcenter, the
same orthocenter and the same incenter have the same vertices, unless the circumcenter is the
orthocenter, that is, unless they are equilateral. -/
theorem range_points_eq_of_centers_eq (hV : Module.finrank ℝ V = 2) {T T' : Triangle ℝ P}
    (hne : T.orthocenter ≠ T.circumcenter) (hO : T'.circumcenter = T.circumcenter)
    (hH : T'.orthocenter = T.orthocenter) (hI : T'.incenter = T.incenter) :
    Set.range T'.points = Set.range T.points := by
  obtain ⟨e⟩ := exists_complex_affineIsometryEquiv hV T.circumcenter
  let f := e.symm.toAffineIsometry
  have h := range_points_eq_complex (T := T.map f.toAffineMap f.injective)
    (T' := T'.map f.toAffineMap f.injective)
    (by rw [orthocenter_map, Simplex.circumcenter_map]; exact f.injective.ne hne)
    (by rw [Simplex.circumcenter_map, Simplex.circumcenter_map, hO])
    (by rw [orthocenter_map, orthocenter_map, hH])
    (by rw [Simplex.incenter_map, Simplex.incenter_map, hI])
  simp only [Simplex.map_points, Set.range_comp] at h
  exact f.injective.image_injective h

/-- The two inequalities in terms of the orthocentroidal circle, the circle on the diameter from the
centroid `O + (H - O)/3` to the orthocenter `H`: they say that `I` is inside it and is not the
nine-point center, the midpoint of `O` and `H`. -/
theorem dist_conditions_iff_mem_orthocentroidal (O H I : P) :
    (2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
      dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2) ↔
      ⟪I -ᵥ AffineMap.lineMap O H (3⁻¹ : ℝ), I -ᵥ H⟫ < 0 ∧ I ≠ midpoint ℝ O H := by
  obtain ⟨u, hu⟩ : ∃ u, u = H -ᵥ O := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = I -ᵥ O := ⟨_, rfl⟩
  have d1 : dist H I = ‖u - v‖ := by rw [hu, hv, vsub_sub_vsub_cancel_right, dist_eq_norm_vsub V]
  have d2 : dist I O = ‖v‖ := by rw [hv, dist_eq_norm_vsub V]
  have d3 : dist H O = ‖u‖ := by rw [hu, dist_eq_norm_vsub V]
  have d4 : I -ᵥ H = v - u := by rw [hu, hv, vsub_sub_vsub_cancel_right]
  have d5 : I -ᵥ AffineMap.lineMap O H (3⁻¹ : ℝ) = v - (3⁻¹ : ℝ) • u := by
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, hu, hv]
  have d6 : I ≠ midpoint ℝ O H ↔ v ≠ (2⁻¹ : ℝ) • u := by
    rw [hu, hv, midpoint, AffineMap.lineMap_apply, ne_eq, ne_eq, ← vsub_eq_zero_iff_eq,
      vsub_vadd_eq_vsub_sub, sub_eq_zero, invOf_eq_inv]
  have e1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪v, u⟫ + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have e2 : ⟪v - (3⁻¹ : ℝ) • u, v - u⟫ = ‖v‖ ^ 2 - 4 / 3 * ⟪v, u⟫ + 1 / 3 * ‖u‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v u]
    ring
  have e3 : ‖v - (2⁻¹ : ℝ) • u‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, u⟫ + 1 / 4 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow]
    norm_num
    ring
  have e4 : v ≠ (2⁻¹ : ℝ) • u ↔ 0 < ‖v - (2⁻¹ : ℝ) • u‖ ^ 2 := by
    rw [← sub_ne_zero, ← norm_pos_iff, sq_pos_iff]
    exact ⟨fun h ↦ h.ne', fun h ↦ (norm_nonneg _).lt_of_ne' h⟩
  rw [d1, d2, d3, d4, d5, d6, e4, e3, e2, e1]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Guinand's theorem with its converse.** In a Euclidean plane, for `H ≠ O`, the points `I` that
are the incenter of a triangle with the circumcenter `O` and the orthocenter `H` are those inside
the orthocentroidal circle, but for the nine-point center. -/
theorem exists_triangle_iff_mem_orthocentroidal (hV : Module.finrank ℝ V = 2) {O H I : P}
    (hne : H ≠ O) :
    (∃ T : Triangle ℝ P, T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
      ⟪I -ᵥ AffineMap.lineMap O H (3⁻¹ : ℝ), I -ᵥ H⟫ < 0 ∧ I ≠ midpoint ℝ O H :=
  (exists_triangle_circumcenter_orthocenter_incenter_iff hV hne).trans
    (dist_conditions_iff_mem_orthocentroidal O H I)

end Plane

end DistanceGeometry
