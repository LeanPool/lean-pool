/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzpSelectedLaws
public import Mathlib.MeasureTheory.Group.Measure

/-! Ordinary time is not a Palm entrance. Put Lebesgue mass across the
actual containing duration before reflecting. No common conditional mean. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Bridge MeasureTheory Set
open scoped ENNReal NNReal
/-- Bi-infinite sequence of nonnegative interval lengths. -/
abbrev Lengths := ℤ→ℝ≥0
/-- Length environment together with a real displacement of the observation origin. -/
abbrev OriginSpace := Lengths × ℝ
/-- Decode a sequential interval index into its phase and integer cycle, given the initial
phase. -/
def slot (b : Bool) (n : ℤ) : Ix :=
  let j := n+(if b then 1 else 0)
  (decide (j%2=1), j/2)
theorem slot_reverse (b : Bool) (n : ℤ) : refIx (if b then 1 else 0) (slot b n)=slot b (-n) := by
  have phase (c : ℤ) :
      decide ((n + c) % 2 = 1) = decide ((-n + c) % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  cases b <;> apply Prod.ext
  · exact phase 0
  · change (if decide ((n + 0) % 2 = 1) = true then
      0 - (n + 0) / 2 - 1 else 0 - (n + 0) / 2) = (-n + 0) / 2
    simp only [decide_eq_true_eq]
    split <;> omega
  · exact phase 1
  · change (if decide ((n + 1) % 2 = 1) = true then
      1 - (n + 1) / 2 - 1 else 1 - (n + 1) / 2) = (-n + 1) / 2
    simp only [decide_eq_true_eq]
    split <;> omega
/-- Read the indexed holding times as a single bi-infinite sequence starting in phase `b`. -/
def center (b : Bool) (v : Holds) : Lengths := fun n => v (slot b n)
/-- Reverse the order of interval lengths around index zero. -/
def turn (v : Lengths) : Lengths := fun n => v (-n)
theorem center_meas (b : Bool) : Measurable (center b) := Measurable.of_eval
    (fun n => measurable_pi_apply (slot b n))
theorem turn_meas : Measurable turn := Measurable.of_eval (fun n => measurable_pi_apply (-n))
/-- Law of the interval lengths as seen from a crossing in the specified phase. -/
def atCross (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool) := (indexed k c hc).map
    (center b)
instance (k c hc b) : IsProbabilityMeasure (atCross k c hc
    b) := (Measure.isProbabilityMeasure_map_iff (center_meas b).aemeasurable).mpr inferInstance
theorem crossing_reversal (k c hc b) : MeasurePreserving turn (atCross k c hc b)
    (atCross k c hc b) := by
  refine ⟨turn_meas,?_⟩
  let z : ℤ := if b then 1 else 0
  let R (v : Holds) := fun i => v (refIx z i)
  have mr : Measurable R := Measurable.of_eval (fun i => measurable_pi_apply _)
  have eq : turn ∘ center b = center b ∘ R := by
    funext v n;change v (slot b (-n))=v (refIx _ (slot b n));rw [slot_reverse]
  rw [atCross,Measure.map_map turn_meas (center_meas _),eq,←Measure.map_map
    (center_meas b) mr,indexed_reversal]
theorem crossing_time (k c hc b) (n : ℤ) : (atCross k c hc b).map (fun v => v n)=expLaw := by
  rw [atCross,Measure.map_map (measurable_pi_apply n) (center_meas b)]
  exact indexed_marginal _ _ _ _
/-- Origins strictly inside interval zero of their length environment. -/
def inside : Set OriginSpace := {p | 0<p.2 ∧ p.2<(p.1 0:ℝ)}
theorem inside_meas : MeasurableSet inside :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd
    (measurable_coe_nnreal_real.comp ((measurable_pi_apply 0).comp measurable_fst)))
/-- Ordinary-origin measure obtained by integrating the offset over the interior of its
interval. -/
def ordinary (k c hc b) := ((atCross k c hc b).prod (volume : Measure ℝ)).restrict inside
instance (k c hc b) : IsProbabilityMeasure (ordinary k c hc b) where
  measure_univ := by
    rw [ordinary,Measure.restrict_apply_univ,Measure.prod_apply inside_meas]
    change (∫⁻ v,volume (Ioo 0 (v 0:ℝ)) ∂atCross k c hc b)=1
    simp only [Real.volume_Ioo,sub_zero,ENNReal.ofReal_coe_nnreal]
    rw [←lintegral_map (g:=fun v : Lengths => v 0) (f:=fun t : ℝ≥0 => (t:ℝ≥0∞))
      (by fun_prop) (measurable_pi_apply 0),crossing_time,exp_mean]
/-- Reverse the length sequence and reflect the offset within its current interval. -/
def mirror (p : OriginSpace) : OriginSpace := (turn p.1,(p.1 0:ℝ)-p.2)
theorem mirror_origin (k c hc b) : MeasurePreserving mirror (ordinary k c hc b)
    (ordinary k c hc b) := by
  have mp : MeasurePreserving mirror ((atCross k c hc b).prod volume) ((atCross k c hc b).prod
    volume) :=
    (crossing_reversal k c hc b).skew_product (g:=fun v a =>
      (v 0:ℝ)-a) (by change Measurable (fun p : OriginSpace => (p.1 0:ℝ)-p.2);fun_prop)
      (ae_of_all _ (fun v => (MeasureTheory.Measure.measurePreserving_sub_left (volume : Measure ℝ)
        (v 0:ℝ)).map_eq))
  have eq : mirror ⁻¹' inside=inside := by
    ext p;change (0<(p.1 0:ℝ)-p.2 ∧ (p.1 0:ℝ)-p.2<(p.1 (-0):ℝ)) ↔ _
    simp only [neg_zero];
    change _ ↔ 0<p.2 ∧ p.2<(p.1 0:ℝ);
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simpa only [ordinary,eq] using mp.restrict_preimage inside_meas
end A62U12.Ideal
