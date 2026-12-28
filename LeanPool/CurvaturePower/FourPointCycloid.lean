/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

/- Modified for Lean Pool: use the shared curve definitions and module imports. -/

module

public import LeanPool.CurvaturePower.Existence
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Euler, E99: the cycloid through four points (§ 13, p. 176)

Leonhard Euler, « Solutio problematis cuiusdam a Celeberrimo Daniele Bernoullio propositi »,
Commentarii academiae scientiarum Petropolitanae 10 (1747), pp. 164–180.

**What the page states.** The curves for which `∫ r ds` is a minimum come from an equation of the
fourth order, so that four points determine them. « Thus the cycloid described through four given
points will have this prerogative over all other curves drawn through the same points, that in it
`∫ r ds` obtains the least value. »

**What this file proves.** Four points do not force a minimum. Take four points on a cycloid
with equally spaced abscissae. Arbitrarily close to the cycloid there are other curves through the
same four points, with a smaller `∫ r ds`. There are such cycloids, with any two end tangents of
which the second is the steeper (`exists_cycloid`).

**The proof.** The first variation of `∫ r ds` leaves at the two ends a term with the tangents
(`variation`). It vanishes only if the tangents are kept. For the curve added here, the biquadratic
that is nought at the four points, it is negative.

**Limits.** The four abscissae are `0`, `1/3`, `2/3` and `1`. If the end tangents are given too, the
cycloid does give the least value: this is `CurvaturePower.IsExtremal.minimum_of_pos`, for `m = 1`.
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set Filter Topology

/-- The biquadratic that is nought at `0`, `1/3`, `2/3` and `1`. -/
noncomputable def h (x : ℝ) : ℝ := x * (x - 1 / 3) * (x - 2 / 3) * (x - 1)

/-- Its first differential. -/
noncomputable def h' (x : ℝ) : ℝ := 4 * x ^ 3 - 6 * x ^ 2 + 22 / 9 * x - 2 / 9

/-- Its second differential. -/
noncomputable def h'' (x : ℝ) : ℝ := 12 * x ^ 2 - 12 * x + 22 / 9

theorem hasDerivAt_h (x : ℝ) : HasDerivAt h (h' x) x := by
  have := ((((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const (1 / 3))).mul
    ((hasDerivAt_id' x).sub_const (2 / 3))).mul ((hasDerivAt_id' x).sub_const 1))
  refine this.congr_deriv ?_
  simp only [h', Pi.mul_apply]
  ring

theorem hasDerivAt_h' (x : ℝ) : HasDerivAt h' (h'' x) x := by
  have := ((((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
    ((hasDerivAt_id' x).const_mul (22 / 9))).sub_const (2 / 9)
  refine this.congr_deriv ?_
  simp only [h'']
  push_cast
  ring

theorem abs_h''_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |h'' x| ≤ 3 := by
  rw [h'', abs_le]
  constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (x - 1 / 2), mul_nonneg hx.1 (sub_nonneg.2 hx.2)]

theorem abs_h_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |h x| ≤ 1 := by
  have h1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  have h2 : |x - 1 / 3| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h3 : |x - 2 / 3| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h4 : |x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [h, abs_mul, abs_mul, abs_mul]
  have e1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have e2 := mul_le_mul e1 h3 (abs_nonneg _) (by norm_num)
  have e3 := mul_le_mul e2 h4 (abs_nonneg _) (by norm_num)
  linarith

/-- The curve with `ε h` added to its ordinates. -/
noncomputable def Curve.bump (γ : Curve 0 1) (ε : ℝ) : Curve 0 1 where
  y x := γ.y x + ε * h x
  p x := γ.p x + ε * h' x
  q x := γ.q x + ε * h'' x
  dy x hx := (γ.dy x hx).add ((hasDerivAt_h x).const_mul ε).hasDerivWithinAt
  dp x hx := (γ.dp x hx).add ((hasDerivAt_h' x).const_mul ε).hasDerivWithinAt
  cq := γ.cq.add (by unfold h''; fun_prop)

/-- Euler's curves for `m = 1` are cycloids: `A q = (1 + pp)²`. -/
theorem cycloid {A : ℝ} {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    A * γ.q x = (1 + γ.p x ^ 2) ^ 2 := by
  rw [hγ x hx, ← rpow_natCast]
  norm_num

/-- `r ds = (1 + pp)²/q dx`, where `q` is positive. -/
theorem density_one {p q : ℝ} (hq : 0 < q) : density 1 p q = (1 + p ^ 2) ^ 2 / q := by
  rw [density, abs_of_pos hq, rpow_neg_one]
  norm_num [div_eq_mul_inv]

/-- The integrand on the changed curve. -/
noncomputable def bumpIntegrand (γ : Curve 0 1) (ε x : ℝ) : ℝ :=
  (1 + (γ.p x + ε * h' x) ^ 2) ^ 2 / (γ.q x + ε * h'' x)

/-- Its differential for `ε`. -/
noncomputable def bumpIntegrandDerivative (γ : Curve 0 1) (ε x : ℝ) : ℝ :=
  4 * (γ.p x + ε * h' x) * h' x * (1 + (γ.p x + ε * h' x) ^ 2) / (γ.q x + ε * h'' x) -
    (1 + (γ.p x + ε * h' x) ^ 2) ^ 2 * h'' x / (γ.q x + ε * h'' x) ^ 2

/-- For small `ε` the second differential stays positive. -/
theorem q_pos {A : ℝ} (hA : 0 < A) {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) {ε : ℝ}
    (hε : |ε| ≤ 1 / (6 * A)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < γ.q x + ε * h'' x := by
  have h1 : 1 / A ≤ γ.q x := by
    rw [div_le_iff₀ hA, mul_comm, cycloid hγ hx]
    nlinarith [sq_nonneg (γ.p x), sq_nonneg (γ.p x ^ 2)]
  have h2 : |ε * h'' x| ≤ 1 / (6 * A) * 3 := by
    rw [abs_mul]
    exact mul_le_mul hε (abs_h''_le hx) (abs_nonneg _) (by positivity)
  have h3 : 1 / (6 * A) * 3 = 1 / A / 2 := by field_simp; norm_num
  have h4 : 0 < 1 / A := by positivity
  linarith [neg_abs_le (ε * h'' x)]

theorem hasDerivAt_bumpIntegrand {γ : Curve 0 1} {ε x : ℝ} (hq : 0 < γ.q x + ε * h'' x) :
    HasDerivAt (fun ε ↦ bumpIntegrand γ ε x) (bumpIntegrandDerivative γ ε x) ε := by
  have h1 : HasDerivAt (fun ε ↦ γ.p x + ε * h' x) (h' x) ε := by
    simpa using ((hasDerivAt_id' ε).mul_const (h' x)).const_add (γ.p x)
  have h2 : HasDerivAt (fun ε ↦ γ.q x + ε * h'' x) (h'' x) ε := by
    simpa using ((hasDerivAt_id' ε).mul_const (h'' x)).const_add (γ.q x)
  refine ((((h1.fun_pow 2).const_add 1).fun_pow 2).fun_div h2 hq.ne').congr_deriv ?_
  rw [bumpIntegrandDerivative]
  field_simp
  push_cast
  ring

@[fun_prop]
theorem continuous_h' : Continuous h' := by unfold h'; fun_prop

@[fun_prop]
theorem continuous_h'' : Continuous h'' := by unfold h''; fun_prop

/-- The first variation: only the tangents at the ends are left. -/
theorem variation {A : ℝ} (hA : 0 < A) {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) :
    ∫ x in (0 : ℝ)..1, bumpIntegrandDerivative γ 0 x =
      -A ^ 2 * (h' 1 / (1 + γ.p 1 ^ 2) ^ 2 - h' 0 / (1 + γ.p 0 ^ 2) ^ 2) := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun x ↦ -A ^ 2 * (h' x / (1 + γ.p x ^ 2) ^ 2))
      (bumpIntegrandDerivative γ 0 x) (Icc 0 1) x := by
    intro x hx
    have hp : 0 < 1 + γ.p x ^ 2 := by positivity
    have h1 := (((γ.dp x hx).fun_pow 2).const_add 1).fun_pow 2
    refine (((hasDerivAt_h' x).hasDerivWithinAt.fun_div h1 (by positivity)).const_mul
      (-A ^ 2)).congr_deriv ?_
    have hq : γ.q x = (1 + γ.p x ^ 2) ^ 2 / A := by
      rw [eq_div_iff hA.ne', mul_comm]; exact cycloid hγ hx
    simp only [bumpIntegrandDerivative, zero_mul, add_zero, hq]
    field_simp
    push_cast
    ring
  have hq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < γ.q x := by
    simpa using q_pos hA hγ (ε := 0) (by rw [abs_zero]; positivity) hx
  have hc : ContinuousOn (bumpIntegrandDerivative γ 0) (Icc 0 1) := by
    unfold bumpIntegrandDerivative
    simp only [zero_mul, add_zero]
    have := γ.continuousOn_slope
    have := γ.cq
    have := continuous_h'
    have := continuous_h''
    fun_prop (disch := intro x hx; have := hq x hx; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  ring

/-- Both are continuous in `ε` and `x` together. -/
theorem continuousOn_bumpIntegrands {A : ℝ} (hA : 0 < A) {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ bumpIntegrand γ z.1 z.2)
        (Icc (-(1 / (6 * A))) (1 / (6 * A)) ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (fun z : ℝ × ℝ ↦ bumpIntegrandDerivative γ z.1 z.2)
        (Icc (-(1 / (6 * A))) (1 / (6 * A)) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨S, hS⟩ : ∃ S, S = Icc (-(1 / (6 * A))) (1 / (6 * A)) ×ˢ Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  rw [← hS]
  have h2 : ∀ z ∈ S, z.2 ∈ Icc (0 : ℝ) 1 := fun z hz ↦ by
    rw [hS] at hz; exact (mem_prod.1 hz).2
  have hne : ∀ z ∈ S, γ.q z.2 + z.1 * h'' z.2 ≠ 0 := fun z hz ↦ by
    refine (q_pos hA hγ ?_ (h2 z hz)).ne'
    rw [hS] at hz
    exact abs_le.2 (mem_prod.1 hz).1
  have cp : ContinuousOn (fun z : ℝ × ℝ ↦ γ.p z.2) S :=
    γ.continuousOn_slope.comp continuousOn_snd h2
  have cq : ContinuousOn (fun z : ℝ × ℝ ↦ γ.q z.2) S := γ.cq.comp continuousOn_snd h2
  have c1 : ContinuousOn (fun z : ℝ × ℝ ↦ h' z.2) S :=
    (continuous_h'.comp continuous_snd).continuousOn
  have c2 : ContinuousOn (fun z : ℝ × ℝ ↦ h'' z.2) S :=
    (continuous_h''.comp continuous_snd).continuousOn
  have a1 := cp.add (continuousOn_fst.mul c1)
  have a2 := cq.add (continuousOn_fst.mul c2)
  have a3 := (a1.pow 2).const_add 1
  exact ⟨(a3.pow 2).div a2 hne, (((a1.const_mul 4).mul c1).mul a3 |>.div a2 hne).sub
    (((a3.pow 2).mul c2).div (a2.pow 2) fun z hz ↦ pow_ne_zero 2 (hne z hz))⟩

/-- The integral on the changed curve has the differential of `variation` at `ε = 0`. -/
theorem hasDerivAt_bumpIntegral {A : ℝ} (hA : 0 < A) {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) :
    HasDerivAt (fun ε ↦ ∫ x in (0 : ℝ)..1, bumpIntegrand γ ε x)
      (∫ x in (0 : ℝ)..1, bumpIntegrandDerivative γ 0 x) 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (6 * A) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have hs : Icc (-d) d ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) d0
  have hq : ∀ ε ∈ Icc (-d) d, ∀ x ∈ Icc (0 : ℝ) 1, 0 < γ.q x + ε * h'' x := fun ε hε x hx ↦
    q_pos hA hγ (by rw [← hd]; exact abs_le.2 hε) hx
  obtain ⟨cF, cF'⟩ := continuousOn_bumpIntegrands hA hγ
  rw [← hd] at cF cF'
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cF'
  have cm (ε : ℝ) : ContinuousOn (fun x : ℝ ↦ (ε, x)) (Icc 0 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have sF : ∀ ε ∈ Icc (-d) d, ContinuousOn (bumpIntegrand γ ε) (Icc 0 1) := fun ε hε ↦
    ContinuousOn.comp (g := fun z : ℝ × ℝ ↦ bumpIntegrand γ z.1 z.2) (f := fun x ↦ (ε, x)) cF (cm ε)
      fun x hx ↦ mk_mem_prod hε hx
  have sF' : ContinuousOn (bumpIntegrandDerivative γ 0) (Icc 0 1) :=
    ContinuousOn.comp (g := fun z : ℝ × ℝ ↦ bumpIntegrandDerivative γ z.1 z.2)
      (f := fun x ↦ ((0 : ℝ), x)) cF' (cm 0)
      fun x hx ↦ mk_mem_prod (mem_of_mem_nhds hs) hx
  have hu : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have b1 : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (bumpIntegrand γ ε) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hs] with ε hε
    exact ((sF ε hε).mono hu).aestronglyMeasurable measurableSet_uIoc
  have b2 : AEStronglyMeasurable (bumpIntegrandDerivative γ 0) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (sF'.mono hu).aestronglyMeasurable measurableSet_uIoc
  have b3 : IntervalIntegrable (bumpIntegrand γ 0) volume 0 1 :=
    (sF 0 (mem_of_mem_nhds hs)).intervalIntegrable_of_Icc zero_le_one
  have b4 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 →
      ∀ ε ∈ Icc (-d) d, ‖bumpIntegrandDerivative γ ε x‖ ≤ C :=
    Eventually.of_forall fun x hx ε hε ↦ hC (ε, x) (mk_mem_prod hε (hu hx))
  have b5 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 → ∀ ε ∈ Icc (-d) d,
      HasDerivAt (fun ε ↦ bumpIntegrand γ ε x) (bumpIntegrandDerivative γ ε x) ε :=
    Eventually.of_forall fun x hx ε hε ↦ hasDerivAt_bumpIntegrand (hq ε hε x (hu hx))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs b1 b3 b2 b4
    intervalIntegrable_const b5).2

theorem energy_bump {A : ℝ} (hA : 0 < A) {γ : Curve 0 1} (hγ : IsExtremal 1 A γ) {ε : ℝ}
    (hε : |ε| ≤ 1 / (6 * A)) : energy 1 (γ.bump ε) = ∫ x in (0 : ℝ)..1, bumpIntegrand γ ε x := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact density_one (q_pos hA hγ hε hx)

/-- **p. 176, § 13**: the cycloid through four points does not give the least `∫ r ds` among the
curves through them. Other curves through the same points, as near to it as one likes, give less. -/
theorem exists_near_energy_lt_through_four_points {A : ℝ} (hA : 0 < A) {γ : Curve 0 1}
    (hγ : IsExtremal 1 A γ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ γ' : Curve 0 1, γ'.y 0 = γ.y 0 ∧ γ'.y (1 / 3) = γ.y (1 / 3) ∧
      γ'.y (2 / 3) = γ.y (2 / 3) ∧ γ'.y 1 = γ.y 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |γ'.y x - γ.y x| ≤ δ) ∧ energy 1 γ' < energy 1 γ := by
  have hneg : ∫ x in (0 : ℝ)..1, bumpIntegrandDerivative γ 0 x < 0 := by
    rw [variation hA hγ]
    have e1 : h' 1 = 2 / 9 := by norm_num [h']
    have e0 : h' 0 = -(2 / 9) := by norm_num [h']
    rw [e1, e0, neg_div, sub_neg_eq_add, neg_mul]
    exact neg_neg_of_pos (by positivity)
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_bumpIntegral hA hγ)).eventually
    (gt_mem_nhds hneg)
  have hs' := hs.filter_mono (nhdsWithin_mono (0 : ℝ) fun x hx ↦ (mem_Ioi.1 hx).ne')
  have hd : 0 < min δ (1 / (6 * A)) := lt_min hδ (by positivity)
  obtain ⟨ε, h1, h2⟩ := (hs'.and (Ioc_mem_nhdsGT hd)).exists
  have hεA : |ε| ≤ 1 / (6 * A) := by rw [abs_of_pos h2.1]; exact h2.2.trans (min_le_right _ _)
  refine ⟨γ.bump ε, ?_, ?_, ?_, ?_, fun x hx ↦ ?_, ?_⟩
  · simp [Curve.bump, h]
  · simp [Curve.bump, h]
  · simp [Curve.bump, h]
  · simp [Curve.bump, h]
  · have e : (γ.bump ε).y x - γ.y x = ε * h x := by simp [Curve.bump]
    rw [e, abs_mul, abs_of_pos h2.1]
    have := mul_le_mul_of_nonneg_left (abs_h_le hx) h2.1.le
    linarith [h2.2.trans (min_le_left _ _)]
  · have h0 : energy 1 γ = ∫ x in (0 : ℝ)..1, bumpIntegrand γ 0 x := by
      rw [← energy_bump hA hγ (ε := 0) (by rw [abs_zero]; positivity)]
      simp [energy, Curve.bump]
    rw [energy_bump hA hγ hεA, h0]
    rw [slope_def_field, sub_zero, div_lt_iff₀ h2.1, zero_mul] at h1
    linarith

/-- There are cycloids of this kind, with any two end tangents of which the second is the
steeper. -/
theorem exists_cycloid (y₀ : ℝ) {p₀ p₁ : ℝ} (hp : p₀ < p₁) :
    ∃ (γ : Curve 0 1) (A : ℝ), 0 < A ∧ IsExtremal 1 A γ ∧ γ.y 0 = y₀ ∧ γ.p 0 = p₀ ∧ γ.p 1 = p₁ := by
  obtain ⟨γ, A, h1, h2, h3, h4⟩ := exists_isExtremal zero_lt_one 1 y₀ hp.ne
  refine ⟨γ, A, ?_, h1, h2, h3, h4⟩
  have e := γ.integral_slopeRate zero_le_one 1
  have hA := h1.ne_zero zero_le_one
  rw [intervalIntegral.integral_congr (g := fun _ ↦ A⁻¹) fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    exact eq_inv_of_mul_eq_one_right (isExtremal_iff.1 h1 x hx), h3, h4] at e
  have : 0 < A⁻¹ := by
    have := strictMono_slopeMap 1 hp
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at e
    linarith
  exact inv_pos.1 this

end CurvaturePower
