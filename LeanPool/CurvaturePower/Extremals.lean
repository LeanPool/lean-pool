/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Curve
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Euler's curves

Along a curve let `u = slopeMap m p`, where `slopeMap m p = ∫₀ᵖ (1 + t²)^(-(3m+1)/(2m)) dt`. Then
`rᵐ ds = |u'|^(-m) dx`, while the end tangents fix the mean of `u'`. Euler's curves
(`IsExtremal`) are those on which `u'` is constant. Bernoulli's inequality for the power `-m` makes
them minima for `m < -1` and `m > 0`, and maxima for `-1 < m < 0`.
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- The function of the slope for which the integral has the form `∫ |u'|^(−m) dx`. -/
noncomputable def slopeMap (m p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..p, (1 + t ^ 2) ^ (-((3 * m + 1) / (2 * m)))

theorem hasStrictDerivAt_slopeMap (m p : ℝ) :
    HasStrictDerivAt (slopeMap m) ((1 + p ^ 2) ^ (-((3 * m + 1) / (2 * m)))) p :=
  ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).rpow_const fun _ ↦
    Or.inl (by positivity)).integral_hasStrictDerivAt 0 p

theorem strictMono_slopeMap (m : ℝ) : StrictMono (slopeMap m) :=
  strictMono_of_hasDerivAt_pos (fun p ↦ (hasStrictDerivAt_slopeMap m p).hasDerivAt)
    fun _ ↦ by positivity

/-- The derivative of `slopeMap` along a curve. -/
noncomputable def Curve.slopeRate (m : ℝ) (γ : Curve a b) (x : ℝ) : ℝ :=
  (1 + γ.p x ^ 2) ^ (-((3 * m + 1) / (2 * m))) * γ.q x

theorem Curve.hasDerivWithinAt_slopeMap (m : ℝ) (γ : Curve a b) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ slopeMap m (γ.p x)) (γ.slopeRate m x) (Icc a b) x :=
  (hasStrictDerivAt_slopeMap m (γ.p x)).hasDerivAt.comp_hasDerivWithinAt x (γ.dp x hx)

theorem Curve.continuousOn_slopeRate (m : ℝ) (γ : Curve a b) :
    ContinuousOn (γ.slopeRate m) (Icc a b) :=
  (((γ.continuousOn_slope.pow 2).const_add 1).rpow_const fun x _ ↦
    Or.inl (by simp only [Pi.pow_apply]; positivity)).mul γ.cq

theorem Curve.integral_slopeRate (hab : a ≤ b) (m : ℝ) (γ : Curve a b) :
    ∫ x in a..b, γ.slopeRate m x = slopeMap m (γ.p b) - slopeMap m (γ.p a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun _ hx ↦ (γ.hasDerivWithinAt_slopeMap m hx).continuousWithinAt)
    (fun _ hx ↦ (γ.hasDerivWithinAt_slopeMap m (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
    ((γ.continuousOn_slopeRate m).intervalIntegrable_of_Icc hab)

/-- `rᵐ ds = |u'|^(−m) dx`, where `u` is `slopeMap` along the curve. -/
theorem density_eq_slopeRate {m : ℝ} (hm : m ≠ 0) (γ : Curve a b) (x : ℝ) :
    density m (γ.p x) (γ.q x) = |γ.slopeRate m x| ^ (-m) := by
  have h : 0 < 1 + γ.p x ^ 2 := by positivity
  rw [Curve.slopeRate, abs_mul, abs_of_pos (rpow_pos_of_pos h _),
    mul_rpow (by positivity) (abs_nonneg _),
    ← rpow_mul h.le, density]
  congr 2
  field_simp

/-- The curves Euler finds: `A q = (1 + p²)^((3m+1)/(2m))`. -/
def IsExtremal (m A : ℝ) (γ : Curve a b) : Prop :=
  ∀ x ∈ Icc a b, A * γ.q x = (1 + γ.p x ^ 2) ^ ((3 * m + 1) / (2 * m))

/-- On these curves, and only on them, `slopeMap` grows uniformly with the abscissa. -/
theorem isExtremal_iff {m A : ℝ} {γ : Curve a b} :
    IsExtremal m A γ ↔ ∀ x ∈ Icc a b, A * γ.slopeRate m x = 1 := by
  refine forall₂_congr fun x _ ↦ ?_
  have h := rpow_pos_of_pos (by positivity : 0 < 1 + γ.p x ^ 2) ((3 * m + 1) / (2 * m))
  rw [Curve.slopeRate, rpow_neg (by positivity), mul_left_comm, inv_mul_eq_one₀ h.ne']
  exact eq_comm

/-- Two curves with the same tangents at the ends. -/
def SameTangents (γ γ' : Curve a b) : Prop := γ'.p a = γ.p a ∧ γ'.p b = γ.p b

theorem IsExtremal.ne_zero (hab : a ≤ b) {m A : ℝ} {γ : Curve a b} (h : IsExtremal m A γ) :
    A ≠ 0 := by
  rintro rfl
  simpa using isExtremal_iff.1 h a (left_mem_Icc.2 hab)

/-- `∫ rᵐ ds` in terms of `A * slopeRate`, which is `1` on Euler's curve. -/
theorem energy_eq {m A : ℝ} (hm : m ≠ 0) (hA : A ≠ 0) (γ : Curve a b) :
    energy m γ = |A| ^ m * ∫ x in a..b, |A * γ.slopeRate m x| ^ (-m) := by
  rw [energy, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h := abs_pos.2 hA
  rw [density_eq_slopeRate hm, abs_mul, mul_rpow h.le (abs_nonneg _), ← mul_assoc,
    ← rpow_add h, add_neg_cancel,
    rpow_zero, one_mul]

/-- On Euler's curve `∫ rᵐ ds` is `|A|^m` times the difference of the abscissae. -/
theorem IsExtremal.energy_eq (hab : a ≤ b) {m A : ℝ} (hm : m ≠ 0) {γ : Curve a b}
    (h : IsExtremal m A γ) : energy m γ = |A| ^ m * (b - a) := by
  rw [CurvaturePower.energy_eq hm (h.ne_zero hab)]
  have h1 : ∀ x ∈ uIcc a b, |A * γ.slopeRate m x| ^ (-m) = 1 := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [isExtremal_iff.1 h x hx, abs_one, one_rpow]
  rw [intervalIntegral.integral_congr h1]
  simp

/-- The mean of `A * slopeRate` is `1` on every curve with the end tangents of Euler's. -/
theorem IsExtremal.integral_slopeRate (hab : a ≤ b) {m A : ℝ} {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') :
    ∫ x in a..b, (1 + -m * (A * γ'.slopeRate m x - 1)) = b - a := by
  have h1 : ∫ x in a..b, A * γ.slopeRate m x = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact isExtremal_iff.1 h x hx]
    simp
  rw [intervalIntegral.integral_const_mul, γ.integral_slopeRate hab, ← ht.1, ← ht.2,
    ← γ'.integral_slopeRate hab] at h1
  have i1 := ((γ'.continuousOn_slopeRate m).intervalIntegrable_of_Icc (μ := volume) hab).const_mul A
  have ic (c : ℝ) : IntervalIntegrable (fun _ ↦ c) volume a b := intervalIntegrable_const
  rw [intervalIntegral.integral_add (ic 1) ((i1.sub (ic 1)).const_mul (-m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 (ic 1),
    intervalIntegral.integral_const_mul, h1]
  simp

/-- Two of Euler's curves with the same constant and the same tangent at the beginning have the same
slope everywhere. -/
theorem IsExtremal.slope_eq {m A : ℝ} {γ γ' : Curve a b} (h : IsExtremal m A γ)
    (h' : IsExtremal m A γ') (ha : γ'.p a = γ.p a) : ∀ x ∈ Icc a b, γ'.p x = γ.p x := by
  intro x hx
  have hA := h.ne_zero (hx.1.trans hx.2)
  refine (strictMono_slopeMap m).injective (eq_of_has_deriv_right_eq (f' := fun _ ↦ A⁻¹)
    (f := fun x ↦ slopeMap m (γ'.p x)) (g := fun x ↦ slopeMap m (γ.p x)) ?_ ?_
    (fun z hz ↦ (γ'.hasDerivWithinAt_slopeMap m hz).continuousWithinAt)
    (fun z hz ↦ (γ.hasDerivWithinAt_slopeMap m hz).continuousWithinAt) (by simp only [ha]) x hx)
  · intro z hz
    have e : γ'.slopeRate m z = A⁻¹ :=
      eq_inv_of_mul_eq_one_right (isExtremal_iff.1 h' z (Ico_subset_Icc_self hz))
    rw [← e]
    exact ((γ'.hasDerivWithinAt_slopeMap m (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hz))
  · intro z hz
    have e : γ.slopeRate m z = A⁻¹ :=
      eq_inv_of_mul_eq_one_right (isExtremal_iff.1 h z (Ico_subset_Icc_self hz))
    rw [← e]
    exact ((γ.hasDerivWithinAt_slopeMap m (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hz))

theorem continuousOn_power {m : ℝ} (A : ℝ) (γ : Curve a b)
    (h : m < 0 ∨ ∀ x ∈ Icc a b, 0 < A * γ.q x) :
    ContinuousOn (fun x ↦ |A * γ.slopeRate m x| ^ (-m)) (Icc a b) := by
  refine ((γ.continuousOn_slopeRate m).const_mul A).abs.rpow_const fun x hx ↦ ?_
  rcases h with h | h
  · exact Or.inr (by linarith)
  · refine Or.inl (abs_pos.2 ?_).ne'
    have := h x hx
    rw [Curve.slopeRate, mul_left_comm]
    positivity

/-- If the power lies above its tangent, Euler's curve gives the least integral. -/
theorem IsExtremal.least (hab : a < b) {m A : ℝ} (hm : m ≠ 0) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ')
    (hc : m < 0 ∨ ∀ x ∈ Icc a b, 0 < A * γ'.q x)
    (hp : ∀ x ∈ Icc a b, A * γ'.slopeRate m x ≠ 1 →
      1 + -m * (A * γ'.slopeRate m x - 1) < |A * γ'.slopeRate m x| ^ (-m)) :
    energy m γ ≤ energy m γ' ∧ (energy m γ' = energy m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  have hA : 0 < |A| ^ m := rpow_pos_of_pos (abs_pos.2 (h.ne_zero hab.le)) m
  rw [h.energy_eq hab.le hm, CurvaturePower.energy_eq hm (h.ne_zero hab.le) γ',
    ← h.integral_slopeRate hab.le ht]
  by_cases hall : ∀ x ∈ Icc a b, A * γ'.slopeRate m x = 1
  · refine ⟨le_of_eq ?_, fun _ ↦ h.slope_eq (isExtremal_iff.2 hall) ht.1⟩
    refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
    rw [uIcc_of_le hab.le] at hx
    simp [hall x hx]
  · push Not at hall
    obtain ⟨z, hz, hz1⟩ := hall
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      ((((γ'.continuousOn_slopeRate m).const_mul A).sub continuousOn_const).const_mul
        (-m) |>.const_add 1)
      (continuousOn_power A γ' hc)
      (fun x hx ↦ by
        by_cases e : A * γ'.slopeRate m x = 1
        · simp [e]
        · exact (hp x (Ioc_subset_Icc_self hx) e).le) ⟨z, hz, hp z hz hz1⟩
    have hlt' := mul_lt_mul_of_pos_left hlt hA
    exact ⟨hlt'.le, fun e ↦ absurd e hlt'.ne'⟩

/-- For `m < −1` the curve found gives the least value of `∫ rᵐ ds`, not the greatest, among
all the curves with the same end tangents, wherever their ends lie on the same two ordinates; and it
is the only one, but for a shift along the ordinates. -/
theorem IsExtremal.minimum (hab : a < b) {m A : ℝ} (hm : m < -1) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') :
    energy m γ ≤ energy m γ' ∧ (energy m γ' = energy m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  refine h.least hab (by linarith) ht (Or.inl (by linarith)) fun x _ hne ↦ ?_
  generalize A * γ'.slopeRate m x = s at *
  rcases le_or_gt 0 s with hs | hs
  · have := one_add_mul_self_lt_rpow_one_add (s := s - 1) (by linarith) (sub_ne_zero.2 hne)
      (by linarith : 1 < -m)
    rw [abs_of_nonneg hs]
    rwa [add_sub_cancel] at this
  · have : 0 ≤ |s| ^ (-m) := by positivity
    nlinarith

/-- For `m > 0`, Euler's curve minimizes the energy among competitors with the same end slopes
and the same strict curvature sign. Equality forces the same slopes throughout the interval. -/
theorem IsExtremal.minimum_of_pos (hab : a < b) {m A : ℝ} (hm : 0 < m) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') (hc : ∀ x ∈ Icc a b, 0 < A * γ'.q x) :
    energy m γ ≤ energy m γ' ∧ (energy m γ' = energy m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  refine h.least hab hm.ne' ht (Or.inr hc) fun x hx hne ↦ ?_
  have hs : 0 < A * γ'.slopeRate m x := by
    have := hc x hx
    rw [Curve.slopeRate, mul_left_comm]
    positivity
  generalize A * γ'.slopeRate m x = s at *
  rw [abs_of_pos hs, rpow_def_of_pos hs]
  have h1 := log_lt_sub_one_of_pos hs hne
  have h2 := add_one_le_exp (log s * -m)
  nlinarith [mul_pos hm (sub_pos.2 h1)]

/-- For `−1 < m < 0`, Euler's curve maximizes the energy among competitors with the same end slopes
and the same weak curvature sign. Equality forces the same slopes throughout the interval. -/
theorem IsExtremal.maximum (hab : a < b) {m A : ℝ} (hm : -1 < m) (hm0 : m < 0) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') (hc : ∀ x ∈ Icc a b, 0 ≤ A * γ'.q x) :
    energy m γ' ≤ energy m γ ∧ (energy m γ' = energy m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  have hA : 0 < |A| ^ m := rpow_pos_of_pos (abs_pos.2 (h.ne_zero hab.le)) m
  have hp : ∀ x ∈ Icc a b, A * γ'.slopeRate m x ≠ 1 →
      |A * γ'.slopeRate m x| ^ (-m) < 1 + -m * (A * γ'.slopeRate m x - 1) := fun x hx hne ↦ by
    have hs : 0 ≤ A * γ'.slopeRate m x := by
      have := hc x hx
      rw [Curve.slopeRate, mul_left_comm]
      positivity
    have := rpow_one_add_lt_one_add_mul_self (s := A * γ'.slopeRate m x - 1) (by linarith)
      (sub_ne_zero.2 hne) (by linarith : 0 < -m) (by linarith)
    rw [abs_of_nonneg hs]
    rwa [add_sub_cancel] at this
  rw [h.energy_eq hab.le hm0.ne, CurvaturePower.energy_eq hm0.ne (h.ne_zero hab.le) γ',
    ← h.integral_slopeRate hab.le ht]
  by_cases hall : ∀ x ∈ Icc a b, A * γ'.slopeRate m x = 1
  · refine ⟨le_of_eq ?_, fun _ ↦ h.slope_eq (isExtremal_iff.2 hall) ht.1⟩
    refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
    rw [uIcc_of_le hab.le] at hx
    simp [hall x hx]
  · push Not at hall
    obtain ⟨z, hz, hz1⟩ := hall
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_power A γ' (Or.inl hm0))
      ((((γ'.continuousOn_slopeRate m).const_mul A).sub continuousOn_const).const_mul
        (-m) |>.const_add 1)
      (fun x hx ↦ by
        by_cases e : A * γ'.slopeRate m x = 1
        · simp [e]
        · exact (hp x (Ioc_subset_Icc_self hx) e).le) ⟨z, hz, hp z hz hz1⟩
    have hlt' := mul_lt_mul_of_pos_left hlt hA
    exact ⟨hlt'.le, fun e ↦ absurd e hlt'.ne⟩


/-- The curves found exist, with any two different tangents at the ends. -/
theorem exists_isExtremal (hab : a < b) (m y₀ : ℝ) {p₀ p₁ : ℝ} (hp : p₀ ≠ p₁) :
    ∃ (γ : Curve a b) (A : ℝ), IsExtremal m A γ ∧ γ.y a = y₀ ∧ γ.p a = p₀ ∧ γ.p b = p₁ := by
  have hL := (sub_pos.2 hab).ne'
  set k := (slopeMap m p₁ - slopeMap m p₀) / (b - a) with hk
  have hk0 : k ≠ 0 := div_ne_zero
    (sub_ne_zero.2 fun e ↦ hp ((strictMono_slopeMap m).injective e).symm) hL
  let u : ℝ → ℝ := fun x ↦ slopeMap m p₀ + k * (x - a)
  have hu (x : ℝ) : HasDerivAt u k x := by
    exact ((((hasDerivAt_id' x).sub_const a).const_mul k).const_add (slopeMap m p₀)).congr_deriv
      (mul_one k)
  let g := Function.invFun (slopeMap m)
  have hg : ∀ p, g (slopeMap m p) = p :=
    Function.leftInverse_invFun (strictMono_slopeMap m).injective
  have cU : Continuous (slopeMap m) :=
    continuous_iff_continuousAt.2 fun p ↦ (hasStrictDerivAt_slopeMap m p).hasDerivAt.continuousAt
  have dg (p : ℝ) : HasDerivAt g ((1 + p ^ 2) ^ ((3 * m + 1) / (2 * m))) (slopeMap m p) := by
    have := ((hasStrictDerivAt_slopeMap m p).to_local_left_inverse (by positivity)
      (Filter.Eventually.of_forall hg)).hasDerivAt
    rwa [rpow_neg (by positivity), inv_inv] at this
  have ub : u b = slopeMap m p₁ := by
    simp only [u, hk]
    field_simp
    ring
  have ua : u a = slopeMap m p₀ := by simp [u]
  have hs : ∀ x ∈ Icc a b, ∃ p, slopeMap m p = u x := by
    intro x hx
    have hr := isPreconnected_range cU
    refine hr.ordConnected.uIcc_subset ⟨p₀, rfl⟩ ⟨p₁, rfl⟩ ?_
    rw [← ua, ← ub]
    rcases le_total 0 k with h | h
    · exact Icc_subset_uIcc ⟨by simp only [u]; nlinarith [hx.1], by simp only [u]; nlinarith [hx.2]⟩
    · exact Icc_subset_uIcc' ⟨by simp only [u]; nlinarith [hx.2],
        by simp only [u]; nlinarith [hx.1]⟩
  have dp : ∀ x ∈ Icc a b,
      HasDerivAt (fun x ↦ g (u x)) ((1 + g (u x) ^ 2) ^ ((3 * m + 1) / (2 * m)) * k) x := by
    intro x hx
    obtain ⟨p, e⟩ := hs x hx
    have h1 := dg p
    rw [e] at h1
    have h2 : g (u x) = p := by rw [← e, hg]
    rw [h2]
    exact h1.comp x (hu x)
  have cp : ContinuousOn (fun x ↦ g (u x)) (Icc a b) :=
    fun x hx ↦ (dp x hx).continuousAt.continuousWithinAt
  refine ⟨⟨fun x ↦ y₀ + ∫ t in a..x, g (u t), fun x ↦ g (u x),
    fun x ↦ (1 + g (u x) ^ 2) ^ ((3 * m + 1) / (2 * m)) * k, ?_,
    fun x hx ↦ (dp x hx).hasDerivWithinAt, ?_⟩, k⁻¹, ?_, by simp, ?_, ?_⟩
  · intro x hx
    have := Fact.mk hx
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      ((cp.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      (cp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (cp x hx)).const_add y₀
  · exact (((cp.pow 2).const_add 1).rpow_const fun x _ ↦
      Or.inl (by simp only [Pi.pow_apply]; positivity)).mul continuousOn_const
  · intro x _
    simp only
    field_simp
  · simp only [ua, hg]
  · simp only [ub, hg]

end CurvaturePower
