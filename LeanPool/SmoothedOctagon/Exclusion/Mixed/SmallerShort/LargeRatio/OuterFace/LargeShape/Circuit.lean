/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LargeRatio.OuterFace
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LargeRatio.SignChange

/-! # Cubic circuits and sign comparisons for the large outer shapes -/

@[expose] public section

namespace SmoothedOctagon

/-- **The four-term cubic identity**: a cubic positive at both ends, with positive
inner control values `f(p) + (q - p)f'(p)/3`, `f(q) - (q - p)f'(q)/3`, is positive on `[p, q]`. -/
theorem lgr_cubic_pos {m0 m1 m2 m3 p q y : ℝ} (hpq : p < q) (hpy : p ≤ y) (hyq : y ≤ q)
    (h0 : 0 < m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3)
    (h1 : 0 < m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3 +
      (q - p) / 3 * (m1 + 2 * m2 * p + 3 * m3 * p ^ 2))
    (h2 : 0 < m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3 -
      (q - p) / 3 * (m1 + 2 * m2 * q + 3 * m3 * q ^ 2))
    (h3 : 0 < m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3) :
    0 < m0 + m1 * y + m2 * y ^ 2 + m3 * y ^ 3 := by
  have e : (q - p) ^ 3 * (m0 + m1 * y + m2 * y ^ 2 + m3 * y ^ 3) =
      (q - y) ^ 3 * (m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3) +
      3 * (y - p) * (q - y) ^ 2 * (m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3 +
        (q - p) / 3 * (m1 + 2 * m2 * p + 3 * m3 * p ^ 2)) +
      3 * (y - p) ^ 2 * (q - y) * (m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3 -
        (q - p) / 3 * (m1 + 2 * m2 * q + 3 * m3 * q ^ 2)) +
      (y - p) ^ 3 * (m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3) := by ring
  have hqp' : 0 < q - p := by linarith
  have hqp : 0 < (q - p) ^ 3 := by positivity
  have hpos : 0 < (q - p) ^ 3 * (m0 + m1 * y + m2 * y ^ 2 + m3 * y ^ 3) := by
    rw [e]
    have t1 : 0 ≤ 3 * (y - p) * (q - y) ^ 2 * (m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3 +
        (q - p) / 3 * (m1 + 2 * m2 * p + 3 * m3 * p ^ 2)) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) h1.le
    have t2 : 0 ≤ 3 * (y - p) ^ 2 * (q - y) * (m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3 -
        (q - p) / 3 * (m1 + 2 * m2 * q + 3 * m3 * q ^ 2)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) h2.le
    rcases eq_or_lt_of_le hyq with hy | hy
    · subst hy
      have : 0 < (y - p) ^ 3 * (m0 + m1 * y + m2 * y ^ 2 + m3 * y ^ 3) := by
        have : 0 < y - p := by linarith
        positivity
      have : 0 ≤ (y - y) ^ 3 * (m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3) := by simp
      linarith
    · have : 0 < (q - y) ^ 3 * (m0 + m1 * p + m2 * p ^ 2 + m3 * p ^ 3) := by
        have : 0 < q - y := by linarith
        positivity
      have : 0 ≤ (y - p) ^ 3 * (m0 + m1 * q + m2 * q ^ 2 + m3 * q ^ 3) :=
        mul_nonneg (pow_nonneg (by linarith) 3) h3.le
      linarith
  exact pos_of_mul_pos_right hpos hqp.le

/-- The sign-change comparison: `p(A)A_m^{r+1} ≥ p(A_m)A^{r+1}` gives `p(A) > 0`. -/
theorem lgr_sc_core {A Am pA pAm : ℝ} {n : ℕ} (hA : 0 ≤ A) (hAm : A ≤ Am) (h0 : A = 0 → 0 < pA)
    (hend : 0 < pAm) (hkey : pAm * A ^ n ≤ pA * Am ^ n) : 0 < pA := by
  rcases eq_or_lt_of_le hA with h | h
  · exact h0 h.symm
  · have hAm0 : 0 < Am := h.trans_le hAm
    have : 0 < pAm * A ^ n := by positivity
    have : 0 < pA * Am ^ n := by linarith
    exact pos_of_mul_pos_left this (by positivity)

theorem lgr_pow_mono {A Am : ℝ} (hA : 0 ≤ A) (hAm : A ≤ Am) (n : ℕ) : A ^ n ≤ Am ^ n :=
  pow_le_pow_left₀ hA hAm n

/-- **One sign change, `r = 2`**: `c₀ > 0`, `c₁, c₂ ≥ 0`, `c₄, c₅ ≤ 0`. -/
theorem lgr_sc2 {l0 l1 l2 l3 l4 l5 : List ℝ} {X A : ℝ} (hX : 2 / 5 ≤ X) (hX7 : X ≤ 7) (hA : 0 ≤ A)
    (hAm : A ≤ 3 / 5 * X + 3 / 5)
    (h0 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l0 X)
    (h1 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l1 X)
    (h2 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l2 X)
    (h4 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → polyHorner l4 X < 0)
    (h5 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → polyHorner l5 X < 0)
    (hend : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner (lgrSlant (3 / 5) (3 / 5) [l0, l1, l2, l3,
      l4, l5]) X) :
    0 < lgrH2 [l0, l1, l2, l3, l4, l5] A X := by
  have he := hend X hX hX7
  rw [lgr_horner_slant] at he
  simp only [lgrH2, List.map, polyHorner] at he ⊢
  set Am := 3 / 5 * X + 3 / 5
  set c0 := polyHorner l0 X; set c1 := polyHorner l1 X; set c2 := polyHorner l2 X
  set c3 := polyHorner l3 X; set c4 := polyHorner l4 X; set c5 := polyHorner l5 X
  have p0 := h0 X hX hX7; have p1 := h1 X hX hX7; have p2 := h2 X hX hX7
  have p4 := h4 X hX hX7; have p5 := h5 X hX hX7
  have hAm0 : 0 ≤ Am := hA.trans hAm
  apply lgr_sc_core (n := 3) hA hAm (fun h => by subst h; simpa using p0) he
  have k0 : 0 ≤ c0 * (Am ^ 3 - A ^ 3) := mul_nonneg p0.le (by linarith [lgr_pow_mono hA hAm 3])
  have k1 : 0 ≤ c1 * (A * Am * (Am ^ 2 - A ^ 2)) :=
    mul_nonneg p1.le (mul_nonneg (mul_nonneg hA hAm0) (by linarith [lgr_pow_mono hA hAm 2]))
  have k2 : 0 ≤ c2 * (A ^ 2 * Am ^ 2 * (Am - A)) :=
    mul_nonneg p2.le (mul_nonneg (by positivity) (by linarith))
  have k4 : 0 ≤ c4 * (A ^ 3 * Am ^ 3 * (A - Am)) :=
    mul_nonneg_of_nonpos_of_nonpos p4.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      linarith))
  have k5 : 0 ≤ c5 * (A ^ 3 * Am ^ 3 * (A ^ 2 - Am ^ 2)) :=
    mul_nonneg_of_nonpos_of_nonpos p5.le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [lgr_pow_mono hA hAm 2]))
  linear_combination k0 + k1 + k2 + k4 + k5

/-- **One sign change, `r = 3`**: `c₀ > 0`, `c₁, c₂, c₃ ≥ 0`, `c₅ ≤ 0`. -/
theorem lgr_sc3 {l0 l1 l2 l3 l4 l5 : List ℝ} {X A : ℝ} (hX : 2 / 5 ≤ X) (hX7 : X ≤ 7) (hA : 0 ≤ A)
    (hAm : A ≤ 3 / 5 * X + 3 / 5)
    (h0 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l0 X)
    (h1 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l1 X)
    (h2 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l2 X)
    (h3 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l3 X)
    (h5 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → polyHorner l5 X < 0)
    (hend : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner (lgrSlant (3 / 5) (3 / 5) [l0, l1, l2, l3,
      l4, l5]) X) :
    0 < lgrH2 [l0, l1, l2, l3, l4, l5] A X := by
  have he := hend X hX hX7
  rw [lgr_horner_slant] at he
  simp only [lgrH2, List.map, polyHorner] at he ⊢
  set Am := 3 / 5 * X + 3 / 5
  set c0 := polyHorner l0 X; set c1 := polyHorner l1 X; set c2 := polyHorner l2 X
  set c3 := polyHorner l3 X; set c4 := polyHorner l4 X; set c5 := polyHorner l5 X
  have p0 := h0 X hX hX7; have p1 := h1 X hX hX7; have p2 := h2 X hX hX7
  have p3 := h3 X hX hX7; have p5 := h5 X hX hX7
  have hAm0 : 0 ≤ Am := hA.trans hAm
  apply lgr_sc_core (n := 4) hA hAm (fun h => by subst h; simpa using p0) he
  have k0 : 0 ≤ c0 * (Am ^ 4 - A ^ 4) := mul_nonneg p0.le (by linarith [lgr_pow_mono hA hAm 4])
  have k1 : 0 ≤ c1 * (A * Am * (Am ^ 3 - A ^ 3)) :=
    mul_nonneg p1.le (mul_nonneg (mul_nonneg hA hAm0) (by linarith [lgr_pow_mono hA hAm 3]))
  have k2 : 0 ≤ c2 * (A ^ 2 * Am ^ 2 * (Am ^ 2 - A ^ 2)) :=
    mul_nonneg p2.le (mul_nonneg (by positivity) (by linarith [lgr_pow_mono hA hAm 2]))
  have k3 : 0 ≤ c3 * (A ^ 3 * Am ^ 3 * (Am - A)) :=
    mul_nonneg p3.le (mul_nonneg (by positivity) (by linarith))
  have k5 : 0 ≤ c5 * (A ^ 4 * Am ^ 4 * (A - Am)) :=
    mul_nonneg_of_nonpos_of_nonpos p5.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      linarith))
  linear_combination k0 + k1 + k2 + k3 + k5

/-- **No sign change, `r = 4`**: `c₀ > 0`, `c₁, …, c₄ ≥ 0` (`c₅` arbitrary). -/
theorem lgr_sc4 {l0 l1 l2 l3 l4 l5 : List ℝ} {X A : ℝ} (hX : 2 / 5 ≤ X) (hX7 : X ≤ 7) (hA : 0 ≤ A)
    (hAm : A ≤ 3 / 5 * X + 3 / 5)
    (h0 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l0 X)
    (h1 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l1 X)
    (h2 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l2 X)
    (h3 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l3 X)
    (h4 : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner l4 X)
    (hend : ∀ X, 2 / 5 ≤ X → X ≤ 7 → 0 < polyHorner (lgrSlant (3 / 5) (3 / 5) [l0, l1, l2, l3,
      l4, l5]) X) :
    0 < lgrH2 [l0, l1, l2, l3, l4, l5] A X := by
  have he := hend X hX hX7
  rw [lgr_horner_slant] at he
  simp only [lgrH2, List.map, polyHorner] at he ⊢
  set Am := 3 / 5 * X + 3 / 5
  set c0 := polyHorner l0 X; set c1 := polyHorner l1 X; set c2 := polyHorner l2 X
  set c3 := polyHorner l3 X; set c4 := polyHorner l4 X; set c5 := polyHorner l5 X
  have p0 := h0 X hX hX7; have p1 := h1 X hX hX7; have p2 := h2 X hX hX7
  have p3 := h3 X hX hX7; have p4 := h4 X hX hX7
  have hAm0 : 0 ≤ Am := hA.trans hAm
  apply lgr_sc_core (n := 5) hA hAm (fun h => by subst h; simpa using p0) he
  have k0 : 0 ≤ c0 * (Am ^ 5 - A ^ 5) := mul_nonneg p0.le (by linarith [lgr_pow_mono hA hAm 5])
  have k1 : 0 ≤ c1 * (A * Am * (Am ^ 4 - A ^ 4)) :=
    mul_nonneg p1.le (mul_nonneg (mul_nonneg hA hAm0) (by linarith [lgr_pow_mono hA hAm 4]))
  have k2 : 0 ≤ c2 * (A ^ 2 * Am ^ 2 * (Am ^ 3 - A ^ 3)) :=
    mul_nonneg p2.le (mul_nonneg (by positivity) (by linarith [lgr_pow_mono hA hAm 3]))
  have k3 : 0 ≤ c3 * (A ^ 3 * Am ^ 3 * (Am ^ 2 - A ^ 2)) :=
    mul_nonneg p3.le (mul_nonneg (by positivity) (by linarith [lgr_pow_mono hA hAm 2]))
  have k4 : 0 ≤ c4 * (A ^ 4 * Am ^ 4 * (Am - A)) :=
    mul_nonneg p4.le (mul_nonneg (by positivity) (by linarith))
  linear_combination k0 + k1 + k2 + k3 + k4

/-- At fixed `x` and `a`, every outer-face numerator is cubic in the beta coordinate. -/
private theorem lgr_large_numerator_length (e₁ e₂ e₃ e₄ c₁ c₂ c₃ x a : ℝ) :
    (lgrNoL e₁ e₂ e₃ e₄ c₁ c₂ c₃ [[x + 1]] [[a]] (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]]
      [[100]] (lgrcD [[x]] [[a]] [[0], [1]])).length ≤ 4 := by
  simp [lgrNoL, lgrWoNL, lgrLoNL, lgrcD, lgrMul2, lgrMul, Horner.mul, lgrSmul2,
    lgrAdd2, lgrAdd, Horner.add, lgrSmul]

/-- The large-shape numerator of the `T` test (`u = u_b`) as a polynomial in `β` (outer variable;
the inner lists are constants in `x`, `α`), computed from the factored formula. -/
noncomputable def lgrFLT (x a : ℝ) : List (List ℝ) :=
  lgrNoL 56 4 56 392 336 (-189) 2352 [[x + 1]] [[a]] (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]] [[100]]
    (lgrcD [[x]] [[a]] [[0], [1]])

theorem lgrFLT_link (x a b : ℝ) :
    lgrNoT (x + 1) a (a + b) (x + 74) 100 (ssDg x b a) = lgrH2 (lgrFLT x a) b 0 := by
  unfold lgrFLT
  rw [lgrNoT.eq_1, lgr_H2_NoL, lgr_H2_cD, lgr_H2_add2]
  simp only [lgrH2, List.map, polyHorner, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- The large-shape numerator of the `T` test is a cubic in `β`. -/
theorem lgrFLT_len (x a : ℝ) : (lgrFLT x a).length ≤ 4 :=
  lgr_large_numerator_length 56 4 56 392 336 (-189) 2352 x a

/-- The large-shape numerator of the `8` test (`u = u_b`) as a polynomial in `β` (outer variable;
the inner lists are constants in `x`, `α`), computed from the factored formula. -/
noncomputable def lgrFL8 (x a : ℝ) : List (List ℝ) :=
  lgrNoL 1008 72 896 7056 5922 (-2618) 36848 [[x + 1]] [[a]] (lgrAdd2 [[a]] [[0], [1]]) [[x
    + 74]] [[100]]
    (lgrcD [[x]] [[a]] [[0], [1]])

theorem lgrFL8_link (x a b : ℝ) :
    lgrNo8 (x + 1) a (a + b) (x + 74) 100 (ssDg x b a) = lgrH2 (lgrFL8 x a) b 0 := by
  unfold lgrFL8
  rw [lgrNo8.eq_1, lgr_H2_NoL, lgr_H2_cD, lgr_H2_add2]
  simp only [lgrH2, List.map, polyHorner, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- The large-shape numerator of the `8` test is a cubic in `β`. -/
theorem lgrFL8_len (x a : ℝ) : (lgrFL8 x a).length ≤ 4 :=
  lgr_large_numerator_length 1008 72 896 7056 5922 (-2618) 36848 x a

/-- The large-shape numerator of the `2` test (`u = u_b`) as a polynomial in `β` (outer variable;
the inner lists are constants in `x`, `α`), computed from the factored formula. -/
noncomputable def lgrFL2 (x a : ℝ) : List (List ℝ) :=
  lgrNoL 504 180 0 3528 2268 7903 (-3528) [[x + 1]] [[a]] (lgrAdd2 [[a]] [[0], [1]]) [[x
    + 74]] [[100]]
    (lgrcD [[x]] [[a]] [[0], [1]])

theorem lgrFL2_link (x a b : ℝ) :
    lgrNo2 (x + 1) a (a + b) (x + 74) 100 (ssDg x b a) = lgrH2 (lgrFL2 x a) b 0 := by
  unfold lgrFL2
  rw [lgrNo2.eq_1, lgr_H2_NoL, lgr_H2_cD, lgr_H2_add2]
  simp only [lgrH2, List.map, polyHorner, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- The large-shape numerator of the `2` test is a cubic in `β`. -/
theorem lgrFL2_len (x a : ℝ) : (lgrFL2 x a).length ≤ 4 :=
  lgr_large_numerator_length 504 180 0 3528 2268 7903 (-3528) x a

private theorem lgrLoN_hasDerivAt {D : ℝ → ℝ} {b slope : ℝ}
    (s a u v : ℝ) (hD : HasDerivAt D slope b) :
    HasDerivAt (fun t ↦ lgrLoN s a u v (D t)) (2 * s * slope * u) b := by
  unfold lgrLoN
  exact (((hD.const_mul (2 * s)).mul_const u).sub_const _)

private theorem lgrWoN_hasDerivAt {D : ℝ → ℝ} {b slope : ℝ}
    (s a u v : ℝ) (hD : HasDerivAt D slope b) :
    HasDerivAt (fun t ↦ lgrWoN s a u v (D t))
      (s * (2 * D b * slope) * u -
        slope * ((6 * a ^ 2 + 1) * (s ^ 2 * (u - v) + v) + (2 * s - 1) * s * v)) b := by
  unfold lgrWoN
  have hSquare : HasDerivAt (fun t ↦ D t ^ 2) (2 * D b * slope) b := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hD.fun_pow 2
  exact HasDerivAt.sub (((hSquare.const_mul s).mul_const u).const_add _) (hD.mul_const _)

private theorem lgr_outer_numerator_hasDerivAt {B D : ℝ → ℝ} {b slope : ℝ}
    (e₁ e₂ e₃ e₄ c₁ c₂ c₃ s a u v : ℝ)
    (hB : HasDerivAt B 1 b) (hD : HasDerivAt D slope b) :
    let d := D b
    let n := (6 * a ^ 2 + 1) * (s ^ 2 * (u - v) + v) + (2 * s - 1) * s * v
    HasDerivAt (fun t ↦
      e₁ * a ^ 2 * B t * lgrLoN s a u v (D t) -
        (e₂ * B t + e₃ * a) * lgrWoN s a u v (D t) -
        e₄ * a ^ 3 * B t ^ 2 * s * u +
        v * (c₁ * a ^ 3 * B t ^ 2 * s + c₂ * a ^ 4 * B t * s + c₃ * a ^ 5 * s))
      (e₁ * a ^ 2 * lgrLoN s a u v d + e₁ * a ^ 2 * B b * (2 * s * slope * u) -
        (e₂ * lgrWoN s a u v d + (e₂ * B b + e₃ * a) * (s * (2 * d * slope) * u - slope * n)) -
        e₄ * a ^ 3 * (2 * B b) * s * u +
        v * (c₁ * a ^ 3 * (2 * B b) * s + c₂ * a ^ 4 * s)) b := by
  have hSquare : HasDerivAt (fun t ↦ B t ^ 2) (2 * B b) b := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hB.fun_pow 2
  have hFirst := (hB.const_mul (e₁ * a ^ 2)).fun_mul (lgrLoN_hasDerivAt s a u v hD)
  have hSecond := ((hB.const_mul e₂).add_const (e₃ * a)).fun_mul (lgrWoN_hasDerivAt s a u v hD)
  have hThird := ((hSquare.const_mul (e₄ * a ^ 3)).mul_const s).mul_const u
  have hFourth :=
    ((((hSquare.const_mul (c₁ * a ^ 3)).mul_const s).fun_add
      ((hB.const_mul (c₂ * a ^ 4)).mul_const s)).add_const (c₃ * a ^ 5 * s)).const_mul v
  simpa only [mul_one] using ((hFirst.fun_sub hSecond).fun_sub hThird).fun_add hFourth

private theorem ssDg_beta_hasDerivAt (x a b : ℝ) :
    HasDerivAt (fun t ↦ ssDg x t a) (2 * (a - x)) b := by
  have h : HasDerivAt (fun t : ℝ ↦ (2 * (a - x)) * t + (a ^ 2 + 1 + 2 * x))
      (2 * (a - x)) b := (hasDerivAt_const_mul (x := b) _).add_const _
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  unfold ssDg
  ring

/-- Evaluate the derivative of the cleared numerator in the beta coordinate using its
scalar product formula. The two affine inputs are `a + b` and `ssDg x b a`. -/
theorem lgr_large_numerator_derivative (e₁ e₂ e₃ e₄ c₁ c₂ c₃ x a b : ℝ) :
    lgrH2 (lgrD2 (lgrNoL e₁ e₂ e₃ e₄ c₁ c₂ c₃ [[x + 1]] [[a]]
      (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]] [[100]] (lgrcD [[x]] [[a]] [[0], [1]]))) b 0 =
      let s := x + 1
      let u := x + 74
      let v : ℝ := 100
      let d := ssDg x b a
      let slope := 2 * (a - x)
      let n := (6 * a ^ 2 + 1) * (s ^ 2 * (u - v) + v) + (2 * s - 1) * s * v
      e₁ * a ^ 2 * lgrLoN s a u v d + e₁ * a ^ 2 * (a + b) * (2 * s * slope * u) -
        (e₂ * lgrWoN s a u v d +
          (e₂ * (a + b) + e₃ * a) * (s * (2 * d * slope) * u - slope * n)) -
        e₄ * a ^ 3 * (2 * (a + b)) * s * u +
        v * (c₁ * a ^ 3 * (2 * (a + b)) * s + c₂ * a ^ 4 * s) := by
  let coefficients := lgrNoL e₁ e₂ e₃ e₄ c₁ c₂ c₃ [[x + 1]] [[a]]
    (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]] [[100]] (lgrcD [[x]] [[a]] [[0], [1]])
  change lgrH2 (lgrD2 coefficients) b 0 = _
  rw [lgr_H2_D]
  have hB : HasDerivAt (fun t : ℝ ↦ a + t) 1 b := (hasDerivAt_id b).const_add a
  have h := lgr_outer_numerator_hasDerivAt e₁ e₂ e₃ e₄ c₁ c₂ c₃ (x + 1) a (x + 74) 100
    hB (ssDg_beta_hasDerivAt x a b)
  refine (poly_hasDerivAt_horner (coefficients.map (fun row ↦ polyHorner row 0)) b).unique
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
  intro t
  change lgrH2 coefficients t 0 = _
  dsimp only [coefficients]
  rw [lgr_H2_NoL, lgr_H2_cD, lgr_H2_add2]
  simp only [lgrH2, List.map, polyHorner, mul_zero, add_zero, zero_add, mul_one]

/-- Combine the numerator and its beta derivative before expanding the control value. -/
theorem lgr_large_numerator_control (e₁ e₂ e₃ e₄ c₁ c₂ c₃ x a b step : ℝ) :
    let coefficients := lgrNoL e₁ e₂ e₃ e₄ c₁ c₂ c₃ [[x + 1]] [[a]]
      (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]] [[100]] (lgrcD [[x]] [[a]] [[0], [1]])
    lgrH2 coefficients b 0 + step * lgrH2 (lgrD2 coefficients) b 0 =
      let s := x + 1
      let u := x + 74
      let v : ℝ := 100
      let total := a + b
      let d := ssDg x b a
      let slope := 2 * (a - x)
      let n := (6 * a ^ 2 + 1) * (s ^ 2 * (u - v) + v) + (2 * s - 1) * s * v
      e₁ * a ^ 2 * ((total + step) * lgrLoN s a u v d + step * total * (2 * s * slope * u)) -
        ((e₂ * (total + step) + e₃ * a) * lgrWoN s a u v d +
          step * (e₂ * total + e₃ * a) * (s * (2 * d * slope) * u - slope * n)) +
        a ^ 3 * s * ((c₁ * v - e₄ * u) * total * (total + 2 * step) +
          v * (c₂ * a * (total + step) + c₃ * a ^ 2)) := by
  dsimp only
  rw [lgr_large_numerator_derivative, lgr_H2_NoL, lgr_H2_cD, lgr_H2_add2]
  simp only [lgrH2, List.map, polyHorner, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- The endpoint value is the control value with zero step. -/
theorem lgr_large_numerator_value (e₁ e₂ e₃ e₄ c₁ c₂ c₃ x a b : ℝ) :
    lgrH2 (lgrNoL e₁ e₂ e₃ e₄ c₁ c₂ c₃ [[x + 1]] [[a]]
      (lgrAdd2 [[a]] [[0], [1]]) [[x + 74]] [[100]] (lgrcD [[x]] [[a]] [[0], [1]])) b 0 =
      let s := x + 1
      let u := x + 74
      let v : ℝ := 100
      let total := a + b
      let d := ssDg x b a
      e₁ * a ^ 2 * (total * lgrLoN s a u v d) -
        (e₂ * total + e₃ * a) * lgrWoN s a u v d +
        a ^ 3 * s * ((c₁ * v - e₄ * u) * total ^ 2 + v * (c₂ * a * total + c₃ * a ^ 2)) := by
  simpa only [zero_mul, mul_zero, add_zero, zero_add, pow_two, mul_assoc] using
    lgr_large_numerator_control e₁ e₂ e₃ e₄ c₁ c₂ c₃ x a b 0

end SmoothedOctagon
