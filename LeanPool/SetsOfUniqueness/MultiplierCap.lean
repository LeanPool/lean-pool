/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Window
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The capped functions `h_α` of the multiplier (PROOF.md, 3)

Let `q_α(w) = (1 - cos w) / (2 α ^ 2) = sin² (w / 2) / α ^ 2`, in Lean `qq α`, and let `H`, in Lean
`HH`, be a smooth profile with `H(t) = t` for `t ≤ 4` and `H(t) = 0` for `t ≥ 9`. For
`0 < α ≤ 1 / 10` the function `h_α = H ∘ q_α` is in the Wiener algebra, with a bound for the norm
that does not depend on `α` (`exists_h`). The multiplier of `Uniq/Multiplier.lean` is built from
these functions.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- Two reals give the same point of the circle iff they differ by an integer multiple of `2π`. -/
theorem coe_eq_iff (x y : ℝ) : (x : 𝕋) = (y : 𝕋) ↔ ∃ n : ℤ, x = y + n * (2 * Real.pi) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [zsmul_eq_mul]; linarith⟩

/-- Every point of the circle has a representative in `[a, a + 2π)`. -/
theorem exists_rep (a : ℝ) (x : 𝕋) : ∃ y ∈ Ico a (a + 2 * Real.pi), (y : 𝕋) = x := by
  have := AddCircle.coe_image_Ico_eq (2 * Real.pi) a
  have h : x ∈ ((↑) : ℝ → 𝕋) '' Ico a (a + 2 * Real.pi) := by rw [this]; exact mem_univ x
  exact h

/-- The cosine of a real number depends only on its point on the circle. -/
theorem cos_eq_of_coe {x y : ℝ} (h : (x : 𝕋) = (y : 𝕋)) : Real.cos x = Real.cos y := by
  obtain ⟨n, rfl⟩ := (coe_eq_iff x y).mp h
  exact Real.cos_add_int_mul_two_pi y n

/-- The cut-off profile of Section 3: `H(t) = t s((9 - t) / 5)`, where `s` is the smooth step. -/
noncomputable def HH (t : ℝ) : ℝ := t * Real.smoothTransition ((9 - t) / 5)

/-- The profile `H` is `C²`. -/
theorem HH_contDiff : ContDiff ℝ 2 HH := by
  unfold HH
  exact contDiff_id.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 5))

/-- `H(t) = t` for `t ≤ 4`. -/
theorem HH_eq_self {t : ℝ} (h : t ≤ 4) : HH t = t := by
  unfold HH; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- `H(t) = 0` for `t ≥ 9`. -/
theorem HH_eq_zero {t : ℝ} (h : 9 ≤ t) : HH t = 0 := by
  unfold HH; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- `H(t) ≥ 0` for `t ≥ 0`. -/
theorem HH_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ HH t := mul_nonneg h (Real.smoothTransition.nonneg _)

/-- `H(t) ≤ 9` for `t ≥ 0`. -/
theorem HH_le {t : ℝ} (h : 0 ≤ t) : HH t ≤ 9 := by
  by_cases h9 : 9 ≤ t
  · rw [HH_eq_zero h9]; norm_num
  · unfold HH
    calc t * _ ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) h
      _ ≤ 9 := by linarith

/-- The function `q_α(w) = (1 - cos w) / (2 α ^ 2)` of Section 3. -/
noncomputable def qq (α w : ℝ) : ℝ := (1 - Real.cos w) / (2 * α ^ 2)

/-- The function `q_α` as a square: `q_α(w) = sin² (w / 2) / α ^ 2`. -/
theorem qq_eq (α w : ℝ) : qq α w = (Real.sin (w / 2)) ^ 2 / α ^ 2 := by
  unfold qq
  have : Real.cos w = 1 - 2 * Real.sin (w / 2) ^ 2 := by
    have := Real.cos_two_mul (w / 2)
    rw [show 2 * (w / 2) = w by ring] at this
    rw [this]; nlinarith [Real.sin_sq_add_cos_sq (w / 2)]
  rw [this]
  by_cases hα : α = 0
  · simp [hα]
  · field_simp; ring

/-- The function `q_α` is not negative. -/
theorem qq_nonneg (α w : ℝ) : 0 ≤ qq α w := by rw [qq_eq]; positivity

/-- If `|sin (w / 2)| ≥ 3 α`, then `q_α(w) ≥ 9`, so that `H(q_α(w)) = 0`. -/
theorem nine_le_qq {α w : ℝ} (hα : 0 < α) (h : 3 * α ≤ |Real.sin (w / 2)|) : 9 ≤ qq α w := by
  rw [qq_eq, le_div_iff₀ (by positivity), ← sq_abs (Real.sin (w / 2))]
  nlinarith [abs_nonneg (Real.sin (w / 2))]

/-- If `9.5 α ≤ |w| ≤ 2π - 9.5 α`, then `|sin (w / 2)| ≥ 3 α`. -/
theorem sin_half_lower {α w : ℝ} (hα : 0 < α) (h : 9.5 * α ≤ |w|)
    (h' : |w| ≤ 2 * Real.pi - 9.5 * α) :
    3 * α ≤ |Real.sin (w / 2)| := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have key : ∀ u : ℝ, 4.75 * α ≤ u → u ≤ Real.pi / 2 → 3 * α ≤ Real.sin u := by
    intro u hu hu'
    have h1 : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin (by linarith) hu'
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi0]
    nlinarith
  have habs : |Real.sin (w / 2)| = |Real.sin (|w| / 2)| := by
    rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [neg_div, Real.sin_neg, abs_neg]
  rw [habs]
  refine le_trans ?_ (le_abs_self _)
  by_cases hc : |w| / 2 ≤ Real.pi / 2
  · exact key _ (by linarith) hc
  · rw [← Real.sin_pi_sub]
    exact key _ (by linarith) (by linarith)

/-- The function `h_α = H ∘ q_α` cut to one period: it is set to `0` for `|w| > 10 α`. -/
noncomputable def hcut (α : ℝ) (w : ℝ) : ℂ :=
  if |w| ≤ 10 * α then ((HH (qq α w) : ℝ) : ℂ) else 0

/-- For `0 < α ≤ 1 / 10` the cut function is `0` near every `w` with `|w| > 9.5 α`. -/
theorem hcut_near_zero {α w : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 10) (h : 9.5 * α < |w|) :
    hcut α =ᶠ[𝓝 w] fun _ => 0 := by
  have : {y : ℝ | 9.5 * α < |y|} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_abs).mem_nhds h
  filter_upwards [this] with y hy
  unfold hcut
  split_ifs with h1
  · have : 9 ≤ qq α y := nine_le_qq hα (sin_half_lower hα (le_of_lt hy)
      (by linarith [Real.pi_gt_three]))
    rw [HH_eq_zero this]; simp
  · rfl

/-- The cut function is `H ∘ q_α` near every `w` with `|w| < 10 α`. -/
theorem hcut_near {α w : ℝ} (h : |w| < 10 * α) :
    hcut α =ᶠ[𝓝 w] fun y => ((HH (qq α y) : ℝ) : ℂ) := by
  have : {y : ℝ | |y| < 10 * α} ∈ 𝓝 w := (isOpen_lt continuous_abs continuous_const).mem_nhds h
  filter_upwards [this] with y hy
  unfold hcut
  rw [ite_eq_left (le_of_lt hy)]

/-- The derivative of `q_α` at `w` is `sin w / (2 α ^ 2)`. -/
theorem qq_hasDerivAt (α w : ℝ) : HasDerivAt (qq α) (Real.sin w / (2 * α ^ 2)) w := by
  unfold qq
  have := ((Real.hasDerivAt_cos w).const_sub 1).div_const (2 * α ^ 2)
  simpa using this

/-- The function `H ∘ q_α` is `C²`. -/
theorem h_contDiff (α : ℝ) : ContDiff ℝ 2 fun y => ((HH (qq α y) : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ 2 (qq α) := by unfold qq; fun_prop
  exact Complex.ofRealCLM.contDiff.comp (HH_contDiff.comp h1)

/-- The cut function is `C²` for `0 < α ≤ 1 / 10`. -/
theorem hcut_contDiff {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 10) : ContDiff ℝ 2 (hcut α) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases h : |w| < 10 * α
  · exact (h_contDiff α).contDiffAt.congr_of_eventuallyEq (hcut_near h)
  · exact contDiffAt_const.congr_of_eventuallyEq (hcut_near_zero hα hα' (by linarith))

/-- The cut functions are window functions on `[-10 α, 10 α]`, with one height for all
`0 < α ≤ 1 / 10`. -/
theorem exists_height : ∃ B : ℝ, 0 < B ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 10 →
    IsWindow (hcut α) (-(10 * α)) (20 * α) B := by
  have hH1 : ContDiff ℝ 1 (deriv HH) := by
    have : ContDiff ℝ (1 + 1) HH := by simpa [one_add_one_eq_two] using HH_contDiff
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have hH2 : Continuous (deriv (deriv HH)) := hH1.continuous_deriv le_rfl
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 25)).exists_bound_of_continuousOn
    hH1.continuous.continuousOn
  obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 25)).exists_bound_of_continuousOn
    hH2.continuousOn
  set K : ℝ := max 9 (max K1 K2) with hK
  have hK9 : 9 ≤ K := le_max_left _ _
  have hKK1 : K1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK2 : K2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K * 10200, by positivity, fun α hα hα' => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  -- values, first and second derivative of `H ∘ q` for `|w| < 10 α`
  have q_le : ∀ w : ℝ, |w| ≤ 10 * α → qq α w ∈ Icc (0 : ℝ) 25 := by
    intro w hw
    refine ⟨qq_nonneg α w, ?_⟩
    rw [qq_eq, div_le_iff₀ (by positivity), ← sq_abs]
    have h1 : |Real.sin (w / 2)| ≤ |w / 2| := Real.abs_sin_le_abs
    have h2 : |w / 2| ≤ 5 * α := by rw [abs_div, abs_two]; linarith
    nlinarith [abs_nonneg (Real.sin (w / 2)), abs_nonneg (w / 2)]
  have sin_le : ∀ w : ℝ, |w| ≤ 10 * α → |Real.sin w / (2 * α ^ 2)| ≤ 5 / α := by
    intro w hw
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * α ^ 2), div_le_div_iff₀ (by positivity) hα]
    have : |Real.sin w| ≤ |w| := Real.abs_sin_le_abs
    nlinarith [abs_nonneg (Real.sin w)]
  have cos_le : ∀ w : ℝ, |Real.cos w / (2 * α ^ 2)| ≤ 1 / (2 * α ^ 2) := by
    intro w
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * α ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one w) (by positivity)
  have d1 : ∀ w : ℝ, HasDerivAt (fun y => ((HH (qq α y) : ℝ) : ℂ))
      ((deriv HH (qq α w) * (Real.sin w / (2 * α ^ 2)) : ℝ) : ℂ) w := by
    intro w
    have h1 : HasDerivAt HH (deriv HH (qq α w)) (qq α w) :=
      (HH_contDiff.differentiable (by norm_num) _).hasDerivAt
    exact (h1.comp w (qq_hasDerivAt α w)).ofReal_comp
  have d1' : deriv (fun y => ((HH (qq α y) : ℝ) : ℂ)) =
      fun w => ((deriv HH (qq α w) * (Real.sin w / (2 * α ^ 2)) : ℝ) : ℂ) :=
    funext fun w => (d1 w).deriv
  have d2 : ∀ w : ℝ, HasDerivAt
      (fun w => ((deriv HH (qq α w) * (Real.sin w / (2 * α ^ 2)) : ℝ) : ℂ))
      (((deriv (deriv HH) (qq α w) * (Real.sin w / (2 * α ^ 2))) * (Real.sin w / (2 * α ^ 2)) +
        deriv HH (qq α w) * (Real.cos w / (2 * α ^ 2)) : ℝ) : ℂ) w := by
    intro w
    have h1 : HasDerivAt (deriv HH) (deriv (deriv HH) (qq α w)) (qq α w) :=
      (hH1.differentiable (by norm_num) _).hasDerivAt
    exact ((h1.comp w (qq_hasDerivAt α w)).mul ((Real.hasDerivAt_sin w).div_const _)).ofReal_comp
  refine ⟨hcut_contDiff hα hα', ?_, ?_, ?_, ?_⟩
  · intro w hw
    unfold hcut
    rw [ite_eq_right]
    intro h
    exact hw ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  · intro w
    unfold hcut
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_of_nonneg (HH_nonneg (qq_nonneg _ _))]
      exact (HH_le (qq_nonneg _ _)).trans (by linarith)
    · rw [norm_zero]; positivity
  · intro w
    by_cases h : |w| < 10 * α
    · rw [(hcut_near h).deriv_eq, d1', Complex.norm_real, norm_mul,
        Real.norm_eq_abs (Real.sin w / _)]
      calc _ ≤ K * (5 / α) := mul_le_mul ((hK1 _ (q_le w h.le)).trans hKK1) (sin_le w h.le)
            (abs_nonneg _) hK0
        _ ≤ K * 10200 / (20 * α) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hα (by positivity)]
          nlinarith [mul_nonneg hK0 hα.le]
    · rw [(hcut_near_zero hα hα' (by linarith)).deriv_eq, deriv_const, norm_zero]; positivity
  · intro w
    by_cases h : |w| < 10 * α
    · rw [(hcut_near h).deriv.deriv_eq, d1', (d2 w).deriv, Complex.norm_real]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (Real.sin w / _),
        Real.norm_eq_abs (Real.cos w / _)]
      have a1 := (hK2 _ (q_le w h.le)).trans hKK2
      have a2 := (hK1 _ (q_le w h.le)).trans hKK1
      have b1 := sin_le w h.le
      have b2 := cos_le w
      calc _ ≤ K * (5 / α) * (5 / α) + K * (1 / (2 * α ^ 2)) := by gcongr
        _ = K * 10200 / (20 * α) ^ 2 := by field_simp; ring
    · rw [(hcut_near_zero hα hα' (by linarith)).deriv.deriv_eq]
      simp only [deriv_const', norm_zero]
      positivity

/-- The function `h_α = H ∘ q_α` is in the Wiener algebra, with a bound for the norm that is the
same for all `0 < α ≤ 1 / 10`. -/
theorem exists_h : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 10 → ∃ g : Wiener, wnorm g ≤ C ∧
    ∀ w : ℝ, ev g (w : 𝕋) = ((HH (qq α w) : ℝ) : ℂ) := by
  obtain ⟨B, hB, hW⟩ := exists_height
  obtain ⟨C, hC, hE⟩ := exists_wiener_of_isWindow
  refine ⟨C * B, by positivity, fun α hα hα' => ?_⟩
  obtain ⟨g, hg, hg', -⟩ := hE (hcut α) (-(10 * α)) (20 * α) B 0 (by positivity) (by linarith)
    (hW α hα hα')
  refine ⟨g, hg, fun w => ?_⟩
  obtain ⟨y, hy, hyw⟩ := exists_rep (-(10 * α)) (w : 𝕋)
  rw [← hyw, hg' y hy]
  have hq : qq α w = qq α y := by unfold qq; rw [cos_eq_of_coe hyw]
  rw [hq]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  unfold hcut
  split_ifs with h
  · rfl
  · have h1 : 10 * α < y := by
      by_contra h2
      exact h (abs_le.mpr ⟨by linarith [hy.1], by linarith⟩)
    have h3 : |y| = y := abs_of_pos (by linarith)
    have : 9 ≤ qq α y := nine_le_qq hα (sin_half_lower hα (by rw [h3]; linarith)
      (by rw [h3]; linarith [hy.2]))
    rw [HH_eq_zero this]; simp

end Uniq
