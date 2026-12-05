/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.Approximation
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Two actual limits: fixed blocks first, then negligible physical
seams as the fixed block size grows. -/

@[expose] public section

namespace C183Blocks
noncomputable section

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
/-- The fixed-block limiting Gaussian characteristic function for block size `b`. -/
def frozenGaussianChar (b : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-(((((b-1:ℕ):ℝ)/(4*(b:ℝ)))*u)^2:ℝ)/2)

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
/-- The characteristic function of the centered Gaussian with variance `1 / 16`. -/
def limitingCurrentChar (u : ℝ) : ℂ :=
  Complex.exp (-((u^2:ℝ):ℂ)/32)

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
/-- The limiting omitted-plaquette variance after normalization for fixed block size `b`. -/
def seamLim (b : ℕ) : ℝ := (1-(((b:ℝ)-1)/(b:ℝ))^2)/16

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
private theorem sub_one_over_self_tends_one :
    Tendsto (fun b : ℕ=>((b:ℝ)-1)/(b:ℝ)) atTop (𝓝 1) := by
  have inv : Tendsto (fun b : ℕ=>(b:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub inv
  apply (show Tendsto (fun b : ℕ=>(1:ℝ)-(b:ℝ)⁻¹) atTop (𝓝 1) from by simpa using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with b hb
  have p : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  field_simp [p.ne']

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
private theorem frozen_gaussian_char_tends_actual_gaussian (u : ℝ) :
    Tendsto (fun b : ℕ=>frozenGaussianChar b u) atTop (𝓝 (limitingCurrentChar u)) := by
  have q := (sub_one_over_self_tends_one.div_const 4).mul_const u
  have hi : Tendsto (fun b : ℕ=>Complex.exp (-((((((b:ℝ)-1)/(b:ℝ))/4)*u)^2:ℝ)/2))
      atTop (𝓝 (limitingCurrentChar u)) := by
    have pc := (Complex.continuous_ofReal.continuousAt.tendsto.comp (q.pow 2)).neg.div_const (2:ℂ)
    have cc := pc.cexp
    convert cc using 1
    · rfl
    · unfold limitingCurrentChar
      congr 1
      push_cast
      ring_nf
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold frozenGaussianChar
  rw [Nat.cast_sub hn]
  congr 1
  push_cast
  field_simp [p.ne']

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
private theorem actual_seam_limit_cost_vanishes (u : ℝ) :
    Tendsto (fun b : ℕ=>|u| *Real.sqrt (seamLim b)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
    (sub_one_over_self_tends_one.pow 2)
  have h0 : Tendsto (fun b : ℕ=>seamLim b) atTop (𝓝 0) := by
    simpa [seamLim] using h.div_const (16:ℝ)
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul |u|

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
private theorem actual_frozen_rescale_error_vanishes (b : ℕ) (bp : 0 < b) (u : ℝ) :
    Tendsto (fun L : ℕ=>|u| *(|((L%b:ℕ):ℝ)|/(L:ℝ))/4) atTop (𝓝 0) := by
  have lim : Tendsto (fun L : ℕ=>|u| *(b:ℝ)/4*(L:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|u| *(b:ℝ)/4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun L=>by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with L lp
    have l0 : (0:ℝ)≤L := by positivity
    have rem : |((L%b:ℕ):ℝ)|≤b := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.mod_lt L bp).le
    calc
      _≤|u| *((b:ℝ)/(L:ℝ))/4 := by gcongr
      _=_ := by ring

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
theorem actual_fair_normalized_vertical_current_char_gaussian (u : ℝ) :
    Tendsto (fun L : ℕ=>normalizedCurrentChar L u) atTop (𝓝 (limitingCurrentChar u)) := by
  apply Metric.tendsto_nhds.2
  intro ε ep
  have small1 := (actual_seam_limit_cost_vanishes u).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have small2 := (Metric.tendsto_nhds.1 (frozen_gaussian_char_tends_actual_gaussian u))
    (ε/4) (by positivity)
  have ex := (eventually_ge_atTop (3:ℕ)).and (small1.and small2)
  obtain ⟨b,b3,es,eg⟩ := ex.exists
  have bp : 0<b := by omega
  let : NeZero b := ⟨Nat.ne_of_gt bp⟩
  have ob : Tendsto (fun L : ℕ=>|u| *Real.sqrt (seamRelativeVariance L b)) atTop
      (𝓝 (|u| *Real.sqrt (seamLim b))) := by
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      (true_seam_variance_limit (by omega))).const_mul |u|
  have ev := ob.eventually (Iio_mem_nhds (Set.mem_Iio.mp es))
  have ec := (actual_frozen_rescale_error_vanishes b bp u).eventually
    (Iio_mem_nhds (show (0:ℝ)<ε/4 by positivity))
  have ef := (Metric.tendsto_nhds.1 (fixed_physical_block_characteristic_gaussian_limit b b3 u))
    (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop b,ev,ec,ef] with L Lb hl hc hf
  have A : dist (normalizedCurrentChar L u) (keptNormalizedChar L b u)<ε/4 := by
    rw [dist_eq_norm]
    exact (native_seam_characteristic_error_bound (b3.trans Lb) b u).trans_lt (Set.mem_Iio.mp hl)
  have B : dist (keptNormalizedChar L b u) (frozenBlockChar L b u)<ε/4 := by
    rw [dist_eq_norm]
    exact (native_kept_frozen_characteristic_error_bound b3 Lb u).trans_lt (Set.mem_Iio.mp hc)
  have C : dist (frozenBlockChar L b u) (frozenGaussianChar b u)<ε/4 := hf
  have D : dist (frozenGaussianChar b u) (limitingCurrentChar u)<ε/4 := eg
  have tri1 :=
    dist_triangle (normalizedCurrentChar L u) (keptNormalizedChar L b u) (limitingCurrentChar u)
  have tri2 :=
    dist_triangle (keptNormalizedChar L b u) (frozenBlockChar L b u) (limitingCurrentChar u)
  have tri3 :=
    dist_triangle (frozenBlockChar L b u) (frozenGaussianChar b u) (limitingCurrentChar u)
  linarith only [A,B,C,D,tri1,tri2,tri3]

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
/-- The fair-law distribution of vertical current divided by the torus side length. -/
def normalizedCurrentProbability (L : ℕ) : ProbabilityMeasure ℝ :=
  if h : L=0 then ⟨Measure.dirac 0,inferInstance⟩ else
    letI : NeZero L := ⟨h⟩
    ⟨(literalFairWordMeasure (Site L)).map
        (fun a=>verticalCurrent (C183Screened.curryMarks a)/(L:ℝ)),
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
        inferInstance⟩

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
/-- The centered Gaussian probability measure with variance `1 / 16`. -/
def nativeCurrentGaussian : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (1/16:ℝ≥0),inferInstance⟩

open Classical Finset Filter Topology MeasureTheory ProbabilityTheory C183Fair C183Gradient in
open C183Dipole in
open scoped NNReal ENNReal in
theorem actual_fair_native_vertical_current_converges_gaussian :
    Tendsto normalizedCurrentProbability atTop (𝓝 nativeCurrentGaussian) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  have h := actual_fair_normalized_vertical_current_char_gaussian u
  have R : charFun (nativeCurrentGaussian : Measure ℝ) u=limitingCurrentChar u := by
    change charFun (gaussianReal 0 (1/16:ℝ≥0)) u=_
    rw [charFun_gaussianReal]
    unfold limitingCurrentChar
    congr 1
    simp
    ring
  rw [R]
  apply h.congr
  intro L
  by_cases e : L=0
  · subst L
    simp [normalizedCurrentProbability,normalizedCurrentChar,charFun_dirac]
  · simp [normalizedCurrentProbability,normalizedCurrentChar,e]

end
end C183Blocks
