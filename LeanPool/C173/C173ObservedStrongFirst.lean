/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeNormalizedDirectionalScore
public import LeanPool.C173.C173RootStrongMeanValueBridge
public import LeanPool.C173.C173NativePhysicalEndpointClock
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # A genuine strong first derivative through the original observation kernel -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace C173.Call47
open Pathwise

private theorem sq_conditional_numerator_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {R D E : Ω → ℝ} (hR : Integrable R ν) (hD : Integrable D ν) (hE : Integrable E ν)
    (hp : ∀ x, 0 < R x) (hSq : ∀ x, (D x) ^ 2 ≤ R x * E x)
    (hr : 0 < ∫ x, R x ∂ν) :
    (∫ x, D x ∂ν) ^ 2 ≤ (∫ x, R x ∂ν) * ∫ x, E x ∂ν := by
  let r := ∫ x, R x ∂ν
  let d := ∫ x, D x ∂ν
  let e := ∫ x, E x ∂ν
  let c := d/r
  have hNN (x : Ω) : 0 ≤ E x - 2 * c * D x + c ^ 2 * R x := by
    apply nonneg_of_mul_nonneg_left _ (hp x)
    nlinarith only [hSq x, sq_nonneg (D x - c * R x)]
  have hh : 0 ≤ ∫ x, (E x - 2 * c * D x + c ^ 2 * R x) ∂ν := integral_nonneg hNN
  have hA : Integrable (fun x ↦ 2 * c * D x) ν := hD.const_mul (2 * c)
  have h1 : Integrable (fun x ↦ E x-2 * c * D x) ν := hE.sub hA
  have h2 : Integrable (fun x ↦ c ^ 2 * R x) ν := hR.const_mul (c ^ 2)
  rw [integral_add h1 h2, integral_sub hE hA, integral_const_mul, integral_const_mul] at hh
  change 0 ≤ e - 2 * c * d + c ^ 2 * r at hh
  have hh' : 0 ≤ e - d ^ 2/r := by
    convert hh using 1
    dsimp only [c]
    field_simp [hr.ne']
    ring
  have h := (div_le_iff₀ hr).mp (sub_nonneg.mp hh')
  simpa only [r, d, e, mul_comm] using h

variable {ι : Type*} [Fintype ι] {H : ℝ}

/-- Conditional integration over the literal unweighted B5 observation
preserves first strong root differentiability under the pointwise
full-law score majorant. (D) is the derivative of the real full-path
density, not a square-root derivative. The quantity (|D|^2/R) is the
full-law squared score times density. No integrability or derivative
hypotheses are imposed outside the physical segment. -/
theorem hasDerivWithinAt_native_observed_root_of_score_envelope
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : Convex ℝ s) {a : ℝ} (ha : a ∈ s)
    (R D : ℝ → StatePath ι H → ℝ) (E : StatePath ι H → ℝ)
    (hEm : Measurable E) (hE : Integrable E μ)
    (hRm : ∀ t ∈ s, Measurable (R t)) (hDm : ∀ t ∈ s, Measurable (D t))
    (hPoint : ∀ t ∈ s, ∀ p, 0 < R t p ∧ R t p ≤ E p ∧ (D t p) ^ 2 ≤ R t p * E p ∧
      HasDerivWithinAt (fun z ↦ R z p) (D t p) s t) :
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let κ := condDistrib id obs μ
    let root (t : ℝ) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if t ∈ s then √(∫ p, R t p ∂κ y) else 0
    let deriv (y : C(Horizon H, ℝ)) :=
      (∫ p, D a p ∂κ y)/(2*√(∫ p, R a p ∂κ y))
    ∃ (hr : ∀ t, MemLp (root t) 2 ν) (hd : MemLp deriv 2 ν),
      HasDerivWithinAt (fun t ↦ (hr t).toLp (root t)) (hd.toLp deriv) s a := by
  classical
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let κ := condDistrib id obs μ
  let r (t : ℝ) (y : C(Horizon H, ℝ)) := ∫ p, R t p ∂κ y
  let d (t : ℝ) (y : C(Horizon H, ℝ)) := ∫ p, D t p ∂κ y
  let e (y : C(Horizon H, ℝ)) := ∫ p, E p ∂κ y
  let f (t : ℝ) (y : C(Horizon H, ℝ)) := if t ∈ s then √(r t y) else 0
  let g (t : ℝ) (y : C(Horizon H, ℝ)) := d t y/(2*√(r t y))
  have hobs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hI : Integrable e ν := integrable_observed_root_majorant μ E hEm hE
  have hprod : Integrable (fun z : C(Horizon H, ℝ) × StatePath ι H ↦ E z.2)
      (μ.map (fun p ↦ (obs p, id p))) :=
    (integrable_map_measure (hEm.comp measurable_snd).aestronglyMeasurable
      (hobs.prodMk measurable_id).aemeasurable).2 hE
  have hCond : ∀ᵐ y ∂ν, Integrable E (κ y) :=
    ((hprod.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      hobs.aemeasurable aemeasurable_id).2 hprod).1
  have hNonneg (p : StatePath ι H) : 0 ≤ E p :=
    (hPoint a ha p).1.le.trans (hPoint a ha p).2.1
  have he₀ (y : C(Horizon H, ℝ)) : 0 ≤ e y := integral_nonneg hNonneg
  have hDR (t : ℝ) (ht : t ∈ s) (p : StatePath ι H) : ‖D t p‖ ≤ E p := by
    have h := hPoint t ht p
    have hh := h.2.2.1.trans (mul_le_mul_of_nonneg_right h.2.1 (hNonneg p))
    rw [Real.norm_eq_abs]
    nlinarith only [hh, sq_abs (D t p), abs_nonneg (D t p), hNonneg p]
  have hrI (t : ℝ) (ht : t ∈ s) (y : C(Horizon H, ℝ)) (hy : Integrable E (κ y)) :
      Integrable (R t) (κ y) :=
    hy.mono' (hRm t ht).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hPoint t ht p).1.le]
      exact (hPoint t ht p).2.1)
  have hdI (t : ℝ) (ht : t ∈ s) (y : C(Horizon H, ℝ)) (hy : Integrable E (κ y)) :
      Integrable (D t) (κ y) :=
    hy.mono' (hDm t ht).aestronglyMeasurable (Eventually.of_forall (hDR t ht))
  have hrPos (t : ℝ) (ht : t ∈ s) (y : C(Horizon H, ℝ)) (hy : Integrable E (κ y)) :
      0 < r t y := by
    have h : Function.support (R t) = univ := by
      ext p
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hPoint t ht p).1.ne'
    change 0 < ∫ p, R t p ∂κ y
    rw [integral_pos_iff_support_of_nonneg (fun p ↦ (hPoint t ht p).1.le) (hrI t ht y hy), h]
    simp
  have hRm' (t : ℝ) (ht : t ∈ s) : Measurable (r t) :=
    ((hRm t ht).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hDm' (t : ℝ) (ht : t ∈ s) : Measurable (d t) :=
    ((hDm t ht).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hEm' : Measurable e := (hEm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hf (t : ℝ) : MemLp (f t) 2 ν := by
    by_cases ht : t ∈ s
    · have hfm : Measurable (f t) := by
        simpa only [f, ite_eq_left ht, Function.comp_def] using
          Real.continuous_sqrt.measurable.comp (hRm' t ht)
      apply (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2
      refine hI.mono' (hfm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hCond] with y hy
      simp only [f, ite_eq_left ht, Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.sq_sqrt (hrPos t ht y hy).le]
      exact integral_mono (hrI t ht y hy) hy (fun p ↦ (hPoint t ht p).2.1)
    · simpa only [f, ite_eq_right ht] using (MemLp.zero' (μ := ν) (p := 2) (ε := ℝ))
  have hGB (t : ℝ) (ht : t ∈ s) (y : C(Horizon H, ℝ)) (hy : Integrable E (κ y)) :
      (g t y) ^ 2 ≤ (e y)/4 := by
    have hr := hrPos t ht y hy
    have hc := sq_conditional_numerator_le (hrI t ht y hy) (hdI t ht y hy) hy
      (fun p ↦ (hPoint t ht p).1) (fun p ↦ (hPoint t ht p).2.2.1) hr
    have hpos : 0 < 4 * r t y := by positivity
    change (d t y/(2*√(r t y))) ^ 2 ≤ (e y)/4
    rw [div_pow, mul_pow, Real.sq_sqrt hr.le, show (2 : ℝ) ^ 2=4 by norm_num,
      div_le_iff₀ hpos]
    calc
      _ ≤ r t y * e y := hc
      _ = _ := by ring
  have hgm : Measurable (g a) := (hDm' a ha).div
    (Real.continuous_sqrt.measurable.comp (hRm' a ha) |>.const_mul 2)
  have hg : MemLp (g a) 2 ν := by
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2
    refine (hI.div_const 4).mono' (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hCond] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hGB a ha y hy
  have hStrong : HasDerivWithinAt (fun t ↦ (hf t).toLp (f t)) (hg.toLp (g a)) s a := by
    have hEcalc : (fun y ↦ (2 * (√(e y)/2)) ^ 2) = e := by
      funext y
      convert Real.sq_sqrt (he₀ y) using 1
      ring
    apply hasDerivWithinAt_toL2_of_derivative_majorant hs ha hf hg (hEcalc ▸ hI)
    filter_upwards [hCond] with y hy
    intro t ht
    have hd : HasDerivWithinAt (fun z ↦ r z y) (d t y) s t :=
      hasDerivWithinAt_integral_on_segment_of_derivative_bound hs ht
        (fun z hz ↦ hrI z hz y hy) hy
        (Eventually.of_forall fun p z hz ↦ ⟨(hPoint z hz p).2.2.2, hDR z hz p⟩)
    have hsq := hd.sqrt (hrPos t ht y hy).ne'
    refine ⟨hsq.congr (fun z hz ↦ by simp only [f, ite_eq_left hz]) (by simp only [f,
      ite_eq_left ht]), ?_⟩
    rw [Real.norm_eq_abs]
    have h2 := hGB t ht y hy
    nlinarith only [h2, sq_abs (g t y), abs_nonneg (g t y), Real.sq_sqrt (he₀ y),
      Real.sqrt_nonneg (e y)]
  exact ⟨hf, hg, hStrong⟩

end C173.Call47
