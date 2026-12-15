/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.One.Grid
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Free profile tests on one interval, before the cut repair (pl:3580, 3589). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem one_profile_error_compare (μ : PtNorm 1) (t h r l : ℝ) (x y : Vertex 1)
    {C θ B g b : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hB : 1 ≤ B)
    (hg : 1 ≤ g) (hb : 1 ≤ b) (hgb : g ≤ 8 * b) (hlog : Real.log (profileH μ t h r x y) ≤ 2 * b)
    (hr : 0 < scaleR μ r t) (hQ : scaleR μ r t ≤ scaleR μ l t) :
    C * ((B * g) ^ θ⁻¹ + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t ≤
      (C * ((8 * B) ^ θ⁻¹ + 2) ^ C) * b ^ (max 1 θ⁻¹ * C) * scaleR μ l t := by
  let p := max 1 θ⁻¹
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h₀ : (B * g) ^ θ⁻¹ ≤ (8 * B) ^ θ⁻¹ * b ^ p := by
    calc
      _ ≤ ((8 * B) * b) ^ θ⁻¹ := Real.rpow_le_rpow (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_left hgb hB₀]) (by positivity)
      _ = _ * b ^ θ⁻¹ := Real.mul_rpow (by positivity) hb₀
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hb (le_max_right ..)) (by positivity)
  have h₁ : b ≤ b ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb (le_max_left 1 θ⁻¹)
  have h₂ : (B * g) ^ θ⁻¹ + Real.log (profileH μ t h r x y) ≤
      ((8 * B) ^ θ⁻¹ + 2) * b ^ p := by linarith only [h₀, hlog, h₁]
  have h₃ : 0 ≤ (B * g) ^ θ⁻¹ + Real.log (profileH μ t h r x y) :=
    add_nonneg (by positivity) (Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h r x
      y)))
  have h₄ := Real.rpow_le_rpow h₃ h₂ hC.le
  have he : (((8 * B) ^ θ⁻¹ + 2) * b ^ p) ^ C =
      ((8 * B) ^ θ⁻¹ + 2) ^ C * b ^ (p * C) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hb₀]
  rw [he] at h₄
  rw [mul_assoc C (((8 * B) ^ θ⁻¹ + 2) ^ C) (b ^ (max 1 θ⁻¹ * C))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₄ hC.le) hQ hr.le (by positivity)

/-- The lower and upper free profile tests hold simultaneously outside an exponentially
small event, uniformly in the length and position of the interval. -/
theorem one_measure_interval_free (P : Measure (Config 1)) (μ : PtNorm 1) (u ε : ℝ)
    {C c θ : ℝ} (hC : 0 < C) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t h : ℝ,
      (∀ r : ℝ, 2 ≤ r → ∀ A : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, A ≤ x.1 → (y.1 : ℝ) ≤ A + 8 * r →
          r ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * r →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ u * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t)) →
    let B := max 1 (1 / c)
    let D := C * ((8 * B) ^ θ⁻¹ + 2) ^ C
    let p := max 1 θ⁻¹ * C
    ∀ A H L z : ℝ, 4 ≤ L → 1 ≤ z →
      P {ω | ¬ ∀ x y : Vertex 1, A ≤ x.1 → (y.1 : ℝ) ≤ A + H → L ≤ ((y.1 - x.1 : ℤ) : ℝ) →
        let l := ((y.1 - x.1 : ℤ) : ℝ)
        let e := D * (z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)) ^ p * scaleR μ l t
        (1 - ε) * profileK μ t l (lineOffset t 0 (y - x)) - e ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ u * l →
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t l (lineOffset t 0 (y - x)) + e)} ≤
        ENNReal.ofReal (M * Real.exp (-z)) := by
  obtain ⟨M, hM, hgrid⟩ := one_measure_grid P hC
  refine ⟨M, hM, ?_⟩
  intro t h hcost
  dsimp only
  let B := max 1 (1 / c)
  let D := C * ((8 * B) ^ θ⁻¹ + 2) ^ C
  let p := max 1 θ⁻¹ * C
  intro A H L z hL hz
  let E (j : ℕ × ℕ × ℤ) : Set (Config 1) :=
    let r := oneScale H j.1
    let a := oneWindowStart A H j.1 j.2.1
    let v := (B * oneGridLevel z j.1 j.2.1 j.2.2) ^ θ⁻¹
    {ω | j.2.2 = 0 ∧ 2 ≤ r ∧ ¬ ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * r →
      r ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * r →
        let l := ((y.1 - x.1 : ℤ) : ℝ)
        let e := C * (v + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t
        (1 - ε) * profileK μ t l (lineOffset t 0 (y - x)) - e ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ u * l →
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t l (lineOffset t 0 (y - x)) + e)}
  have hB : 1 ≤ B := le_max_left ..
  have hcB : 1 ≤ c * B := by rw [mul_comm]; exact (div_le_iff₀ hc).mp (le_max_right ..)
  have htail (j : ℕ × ℕ × ℤ) :
      P (E j) ≤ ENNReal.ofReal (C * Real.exp (-oneGridLevel z j.1 j.2.1 j.2.2)) := by
    by_cases hj : j.2.2 = 0 ∧ 2 ≤ oneScale H j.1
    · let r := oneScale H j.1
      let g := oneGridLevel z j.1 j.2.1 j.2.2
      let v := (B * g) ^ θ⁻¹
      have hg := one_gridLevel_ge_one hz j.1 j.2.1 j.2.2
      obtain ⟨hv, hvp⟩ := one_rpow_threshold hB hθ hg
      obtain ⟨Z, _, hZ, hZtail, hZae⟩ := hcost r hj.2 (oneWindowStart A H j.1 j.2.1)
      have hh := hZtail v hv
      have hcmp : ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) ≤
          ENNReal.ofReal (C * Real.exp (-g)) := by
        apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le)
        rw [show v ^ θ = B * g from hvp, ← mul_assoc]
        exact neg_le_neg (le_mul_of_one_le_left (zero_le_one.trans hg) hcB)
      refine le_trans ?_ (hh.trans hcmp)
      apply measure_mono_ae
      filter_upwards [hZae] with ω hω hbad
      apply lt_of_not_ge
      intro hvZ
      apply hbad.2.2
      intro x y hx hy hlo hhi
      have hErr : C * (Z ω + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t ≤
          C * (v + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by
            have hh := Real.log_nonneg (one_le_two.trans (one_profileH_ge_two μ t h r x y))
            linarith only [hZ ω, hh]) (add_le_add_left hvZ _) hC.le) hC.le)
          (Real.sSup_nonneg fun _ hr => hr.1.le : 0 ≤ scaleR μ r t)
      obtain ⟨hlo', hup⟩ := hω x y hx hy hlo hhi
      exact ⟨(sub_le_sub_left hErr _).trans hlo',
        fun h => ((hup h).2).trans (add_le_add_right hErr _)⟩
    · have hEmpty : E j = ∅ := by ext ω; exact iff_false_intro fun hh => hj ⟨hh.1, hh.2.1⟩
      rw [hEmpty, measure_empty]
      exact zero_le
  refine (measure_mono (t := ⋃ j, E j) ?_).trans (hgrid z E htail)
  intro ω hω
  by_contra hgood
  apply hω
  intro x y hx hy hlL
  let l := ((y.1 - x.1 : ℤ) : ℝ)
  have hle : l = (y.1 : ℝ) - x.1 := Int.cast_sub ..
  have hl : 0 < l := by change L ≤ l at hlL; linarith only [hL, hlL]
  have hlH : l ≤ H := by linarith only [hle, hx, hy]
  obtain ⟨m, hrlo, hrhi, hm⟩ := one_exists_dyadic_scale hl hlH
  let r := oneScale H m
  have hr : 2 ≤ r := by change l / 2 ≤ r at hrlo; change L ≤ l at hlL; linarith only [hL, hlL, hrlo]
  have hr₀ : 0 < r := by linarith only [hr]
  have hxH : (x.1 : ℝ) ≤ A + H := by linarith only [hle, hl, hy]
  obtain ⟨q, hqx, hxq, hq⟩ := one_exists_time_cell m hl hrlo hx hxH
  have hW := scaleW_pos μ hr₀ t
  have hWl := scaleW_pos μ hl t
  have hQ := (Provider.scaleR_spec μ hr₀ t).1
  have hQl := (Provider.scaleR_spec μ hl t).1
  have hQrle := scaleR_mono μ hr₀ hrhi t
  have hl2 : l ≤ 2 * r := by change l / 2 ≤ r at hrlo; linarith only [hrlo]
  have hcomp := one_compare_scales μ t hr₀ hrhi hl2 hQ hQl (scaleR_le_sqrt_mul μ hr₀ hrhi t)
  have hHcomp := one_profileH_le μ t h r l x y hW hWl hcomp
  let g := oneGridLevel z m q 0
  let base := z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)
  have hbase := one_error_base_ge_one μ t h H l z x y hz hl hlH
  have hg := one_gridLevel_ge_one hz m q 0
  have hHH := one_profileH_ge_two μ t h l x y
  have hi : 2 + |((0 : ℤ) : ℝ)| ≤ 3 * profileH μ t h l x y := by
    simp only [Int.cast_zero, abs_zero, add_zero]
    linarith only [hHH]
  have hlev : g ≤ 8 * base := one_gridLevel_le_error_base μ t h H l z x y m q 0 hz hl hlH hm hq hi
  have hlog : Real.log (profileH μ t h r x y) ≤ 2 * base := by
    have hh := Real.log_le_log (zero_lt_two.trans_le (one_profileH_ge_two μ t h r x y)) hHcomp
    rw [Real.log_mul (by norm_num) (zero_lt_two.trans_le hHH).ne'] at hh
    have hlog₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlogL : 0 ≤ Real.log (2 + H / l) := Real.log_nonneg (by
      have hn := div_nonneg (hl.trans_le hlH).le hl.le
      linarith only [hn])
    have hlogH := Real.log_nonneg (one_le_two.trans hHH)
    dsimp [base]
    linarith only [hh, hlog₂, hlogL, hlogH, hz]
  have hErr : C * ((B * g) ^ θ⁻¹ + Real.log (profileH μ t h r x y)) ^ C * scaleR μ r t ≤
      D * base ^ p * scaleR μ l t :=
    one_profile_error_compare μ t h r l x y hC hθ hB hg hbase hlev hlog hQ hQrle
  have hlo : r ≤ ((y.1 - x.1 : ℤ) : ℝ) := hrhi
  have hhi : ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * r := by change l ≤ _; linarith only [hl2, hr]
  have hx'y : (y.1 : ℝ) ≤ oneWindowStart A H m q + 8 * r := by
    change (x.1 : ℝ) ≤ oneWindowStart A H m q + r at hxq
    linarith only [hle, hxq, hl2, hr]
  have hno : ω ∉ E (m, q, 0) := fun hh => hgood (mem_iUnion.mpr ⟨_, hh⟩)
  have hwin : _ := not_not.mp (fun hbad => hno ⟨rfl, hr, hbad⟩)
  obtain ⟨hhlo, hhhi⟩ := hwin x y hqx hx'y hlo hhi
  exact ⟨(sub_le_sub_left hErr _).trans hhlo, fun h => (hhhi h).trans (add_le_add_right hErr _)⟩

end FPPCurvature
