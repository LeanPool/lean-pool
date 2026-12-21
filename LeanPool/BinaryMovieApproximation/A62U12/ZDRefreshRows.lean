/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZWindow
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Pay the actual stochastic register refresh and the mark-conditioned density
discrepancy per reached entrance. Counting measure is used for the finite
register and an arbitrary measure (in particular Lebesgue) for durations. -/

@[expose] public section
noncomputable section
namespace A62U12.Window
open MeasureTheory Set
open scoped ENNReal
variable {J T : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace T]

/-- Joint weight of a chosen mark and its associated draw. -/
def draw (K : J → ℝ≥0∞) (f : J × T → ℝ≥0∞) (z : J × T) := K z.1 * f z

omit [Fintype J] in
theorem draw_meas [Finite J] (K : J → ℝ≥0∞) (f : J × T → ℝ≥0∞) (hf : Measurable f) :
    Measurable (draw K f) := ((measurable_of_countable K).comp measurable_fst).mul hf

theorem draw_integral (μ : Measure T) [SFinite μ] (K : J → ℝ≥0∞)
    (f : J × T → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, draw K f z ∂(Measure.count.prod μ)) = ∑ j, K j * ∫⁻ t, f (j,t) ∂μ := by
  rw [lintegral_prod _ (draw_meas K f hf).aemeasurable, lintegral_count, tsum_fintype]
  apply Finset.sum_congr rfl; intro i _
  exact lintegral_const_mul (μ:=μ) (f:=fun t => f (i,t)) (K i) (hf.comp measurable_prodMk_left)

theorem draw_le (μ : Measure T) [SFinite μ] (K : J → ℝ≥0∞)
    (hK : ∑ j, K j = 1) (f : J × T → ℝ≥0∞) (hf : Measurable f) (e : ℝ≥0∞)
    (he : ∀ j, ∫⁻ t, f (j, t) ∂μ ≤ e) :
    (∫⁻ z, draw K f z ∂(Measure.count.prod μ)) ≤ e := by
  rw [draw_integral μ K f hf]
  calc
    _ ≤ ∑ j, K j * e := Finset.sum_le_sum (fun j _ => mul_le_mul_right (he j) _)
    _ = e := by rw [← Finset.sum_mul,hK,one_mul]

/-- Weighted sum of the original draw and the refresh draw from the alternative mark law. -/
def refreshed (s d : ℝ≥0∞) (K R : J → ℝ≥0∞) (g : J × T → ℝ≥0∞) (z : J × T) :=
  s * draw K g z + d * draw R g z

/-- Pointwise error allowance for the retained and refreshed parts of a draw. -/
def refreshError (s d : ℝ≥0∞) (K R : J → ℝ≥0∞) (f g b : J × T → ℝ≥0∞) (z : J × T) :=
  s * draw K b z + d * (draw K f z + draw R g z)

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace T] in
/-- s=1-η,d=η. Independent post-cut redraw is R; old transition is K. -/
theorem refresh_dominates (s d : ℝ≥0∞) (hs : s + d = 1) (K R : J → ℝ≥0∞)
    (f g b : J × T → ℝ≥0∞) (hfg : ∀ z, f z ≤ g z + b z)
    (hgf : ∀ z, g z ≤ f z + b z) (z : J × T) :
    draw K f z ≤ refreshed s d K R g z + refreshError s d K R f g b z ∧
    refreshed s d K R g z ≤ draw K f z + refreshError s d K R f g b z := by
  have split : draw K f z = s * draw K f z + d * draw K f z := by rw [←add_mul,hs,one_mul]
  have l : s*draw K f z ≤ s*draw K g z + s*draw K b z := by
    simpa only [draw,mul_add] using mul_le_mul_right (mul_le_mul_right (hfg z) (K z.1)) s
  have r : s*draw K g z ≤ s*draw K f z + s*draw K b z := by
    simpa only [draw,mul_add] using mul_le_mul_right (mul_le_mul_right (hgf z) (K z.1)) s
  constructor
  · calc
      _ = _ := split
      _ ≤ (s*draw K g z+s*draw K b z) + d*draw K f z := add_le_add_left l _
      _ ≤ _ := by
        simp only [refreshed,refreshError,mul_add]
        calc
          _ ≤ ((s*draw K g z+s*draw K b z) + d*draw K f z) + (d*draw R g z+d*draw R g z) :=
            le_self_add
          _ = _ := by ac_rfl
  · calc
      _ ≤ (s*draw K f z+s*draw K b z) + d*draw R g z := add_le_add_left r _
      _ ≤ _ := by
        simp only [refreshError,mul_add]
        conv_rhs => enter [1]; rw [split]
        calc
          _ ≤ ((s*draw K f z+s*draw K b z) + d*draw R g z) + (d*draw K f z+d*draw K f z) :=
            le_self_add
          _ = _ := by ac_rfl

theorem refresh_error_integral (μ : Measure T) [SFinite μ] (s d : ℝ≥0∞)
    (K R : J → ℝ≥0∞) (hK : ∑ j, K j = 1) (hR : ∑ j, R j = 1)
    (f g b : J × T → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hb : Measurable b) (e : ℝ≥0∞)
    (hf1 : ∀ j, ∫⁻ t, f (j, t) ∂μ ≤ 1) (hg1 : ∀ j, ∫⁻ t, g (j, t) ∂μ ≤ 1)
    (hcost : ∀ j, ∫⁻ t, b (j, t) ∂μ ≤ e) :
    (∫⁻ z, refreshError s d K R f g b z ∂(Measure.count.prod μ)) ≤
      s*e + d*(1+1) := by
  have hm := (draw_meas K f hf).add (draw_meas R g hg)
  unfold refreshError
  rw [lintegral_add_left (f:=fun z => s*draw K b z) (measurable_const.mul (draw_meas K b hb)) _,
      lintegral_const_mul s (draw_meas K b hb),
      lintegral_const_mul d (f:=fun z => draw K f z + draw R g z) hm,
      lintegral_add_left (draw_meas K f hf) (draw R g)]
  exact add_le_add (mul_le_mul_right (draw_le μ K hK b hb e hcost) _)
    (mul_le_mul_right (add_le_add (draw_le μ K hK f hf 1 hf1) (draw_le μ R hR g hg 1 hg1)) _)

end A62U12.Window
