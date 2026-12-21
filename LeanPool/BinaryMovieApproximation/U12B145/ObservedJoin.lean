/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B143.Witness
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzjOriginalWindow

/-! The same measured short proxy bin as the original finite experiment
is identified with its physical marked density by stationary translation.
An actual one-coordinate grid event excludes monochromatic competitors. -/

@[expose] public section
namespace U12B145
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
  A62U12.Bridge U12B136 U12B139 U12B143
open scoped ENNReal NNReal
noncomputable section


theorem phase_origin_mass (k c hc) (a b : Bool) :
    phaseFilm k c hc a {f | f 0=b}=if a=b then 1 else 0 := by
  have m : MeasurableSet {f : Film | f 0=b} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  rw [phaseFilm,Measure.map_apply (paint_meas ..) m]
  let P := ordinary k c hc a
  have h : ∀ᵐ p ∂P,paintAt true a p 0=a := by
    filter_upwards [physical_good k c hc a,
      ae_restrict_mem (μ:=(atCross k c hc a).prod volume) inside_meas] with p hp hi
    exact origin_color a hp hi
  by_cases eq : a=b
  · rw [ite_eq_left eq,←measure_univ (μ:=P)]
    apply measure_congr
    filter_upwards [h] with p hp
    change (paintAt true a p 0=b) ↔ True
    rw [hp]
    exact (iff_true_intro eq)
  · rw [ite_eq_right eq,←measure_empty (μ:=P)]
    apply measure_congr
    filter_upwards [h] with p hp
    change (paintAt true a p 0=b) ↔ False
    rw [hp]
    exact (iff_false_intro eq)

theorem ideal_color_mass (k c hc) (t : ℝ) (b : Bool) :
    idealFilm k c hc {f | f t=b}=(2:ℝ≥0∞)⁻¹ := by
  let E : Set Film := {f | f 0=b}
  have m : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have eq : {f : Film | f t=b}=slide t ⁻¹' E := by
    ext f
    change f t=b ↔ f (0+t)=b
    rw [zero_add]
  rw [eq,←Measure.map_apply (slide_meas t) m,ideal_stationary]
  rw [idealFilm,_root_.add_apply,_root_.smul_apply,_root_.smul_apply]
  change (2:ℝ≥0∞)⁻¹ * phaseFilm k c hc false E+
    (2:ℝ≥0∞)⁻¹ * phaseFilm k c hc true E=_
  rw [phase_origin_mass,phase_origin_mass]
  cases b <;> simp

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] in
omit [Fintype X] in
theorem grid_has_color [Finite X] (k c hc) (P : Measure (ℝ → X)) (b : X → Bool) (n : ℕ) (h L ε : ℝ)
    (small : ε < 1 / 2)
    (tv :
      eventTV ((idealFilm k c hc).map (gridPrefix n h L))
          ((P.map (nativeTape b h)).map (takeFrames n)) ≤
        ENNReal.ofReal ε)
    (a : Bool) : ∃ i, b i = a := by
  classical
  let := Fintype.ofFinite X
  let E : Set (Frames n) := {f | f 0 = a}
  have m : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have e : gridPrefix n h L ⁻¹' E = {f : Film | f (-L) = a} := by
    ext f
    change f ((↑((0 : Fin (n + 1)).val) : ℝ) * h - L) = a ↔ f (-L) = a
    simp
  have O : ((idealFilm k c hc).map (gridPrefix n h L)) E = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply (prefix_meas ..) m, e, ideal_color_mass]
  by_contra! no
  have bad : (takeFrames n ∘ nativeTape b h) ⁻¹' E = ∅ := by
    ext f
    change b (f ((↑((0 : Fin (n + 1)).val) : ℝ) * h)) = a ↔ False
    exact iff_false_intro (no _)
  have q : ((P.map (nativeTape b h)).map (takeFrames n)) E = 0 := by
    rw [Measure.map_map (takeFrames_meas n) (nativeTape_meas b h),
      Measure.map_apply ((takeFrames_meas n).comp (nativeTape_meas b h)) m, bad,
      measure_empty]
  have u := ((eventTV_le _ _ _).mp tv E m).1
  rw [O, q, zero_add] at u
  have ht : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
    norm_num
  rw [← ht] at u
  exact not_lt_of_ge u ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr small)

theorem measured_nativeBin (C : Rival X) (b : X → Bool) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (stat : ∀ d, P.map (timeShift d) = P) (k : ℕ) {u v z L R l r : ℝ} (hu : 0 ≤ u)
    (hv : u ≤ v) (hz : 0 ≤ z) (hl : 0 ≤ l) (hr : l ≤ r) (left : reach k v z ≤ L)
    (right : u + r + reach k v z ≤ R) :
    ((P.map Subtype.val).map (readWindow b 0 (L + R))) (windowTest k u v z L R (times l r)) =
      ENNReal.ofReal (nativeBin C b k u v z hu hv hz l r) := by
  rw [Measure.map_map (readWindow_meas ..) measurable_subtype_coe, ←
    translated_native P stat b (-L) (L + R)]
  exact original_native_window C b P law k hu hv hz hl hr left right

end
end U12B145
