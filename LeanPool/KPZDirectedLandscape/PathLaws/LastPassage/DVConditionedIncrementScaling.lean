/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedIncrementSuffix

/-! # Scaling of the independent bridge comparator -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The top readout at an interior time scales as the time-one entrance law,
as in Dauvergne–Virág (18). -/
theorem dvCoalescedBridge_top_eval_map (k : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) (hu : 0 < (u : ℝ)) (huT : (u : ℝ) < T) :
    (dvCoalescedBridge (k + 1) T hT :
      Measure (Fin (k + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun X => X (Fin.last k) u) =
    (brownianChamberEntranceMeasure (k + 1) 1).map
      (fun x => Real.sqrt ((u : ℝ) * (T - u) / T) * x.val (Fin.last k)) := by
  have h := dvCoalescedBridge_eval_map (k + 1) T hT u hu huT
  have he : Measurable (fun x : Fin (k + 1) → ℝ => x (Fin.last k)) := measurable_pi_apply _
  have hf : Measurable (fun X : Fin (k + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => X i u) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  have hg : Measurable (fun x : BrownianChamber (k + 1) =>
      fun i => Real.sqrt ((u : ℝ) * (T - u) / T) * x.val i) :=
    Measurable.of_eval fun i => measurable_const.mul
      ((measurable_pi_apply i).comp measurable_subtypeVal)
  have h' := congrArg (Measure.map (fun x : Fin (k + 1) → ℝ => x (Fin.last k))) h
  rw [Measure.map_map he hf, Measure.map_map he hg] at h'
  exact h'

/-- Reflection and scaling identify either signed readout in Dauvergne–Virág (18). -/
theorem dvCoalescedBridge_signed_eval_map (k : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) (hu : 0 < (u : ℝ)) (huT : (u : ℝ) < T)
    (upper : Bool) :
    (if upper then (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k) u)
      else (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0 u) : ProbabilityMeasure ℝ).toMeasure
        =
    (brownianChamberEntranceMeasure (k + 1) 1).map
      (fun x => Real.sqrt ((u : ℝ) * (T - u) / T) * x.val (Fin.last k)) := by
  cases upper
  · simp only [Bool.false_eq_true, ite_false, ProbabilityMeasure.toMeasure_map]
    have h := congrArg (fun μ : ProbabilityMeasure C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      μ.map (fun p => p u)) (dvCoalescedBridge_neg_bottom_map k T hT)
    have h' := congrArg ProbabilityMeasure.toMeasure h
    simp only [ProbabilityMeasure.toMeasure_map] at h'
    rw [Measure.map_map (ContinuousMap.measurable_eval u) (by fun_prop)] at h'
    rw [Measure.map_map (ContinuousMap.measurable_eval u)
      (measurable_pi_apply (Fin.last k))] at h'
    simpa only [Function.comp_def, neg_apply] using
      h'.trans (dvCoalescedBridge_top_eval_map k T hT u hu huT)
  · simp only [ite_true, ProbabilityMeasure.toMeasure_map]
    exact dvCoalescedBridge_top_eval_map k T hT u hu huT

/-- The signed coalesced bridge readout vanishes at each pin, as in
Dauvergne–Virág (18). -/
theorem dvCoalescedBridge_signed_endpoint_map (k : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (upper right : Bool) :
    let u : Icc (0 : ℝ) (T : ℝ) := if right then ⟨T, T.coe_nonneg, le_rfl⟩
      else ⟨0, le_rfl, hT.le⟩
    (if upper then (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k) u)
      else (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0 u) : ProbabilityMeasure ℝ).toMeasure
        =
      Measure.dirac 0 := by
  intro u
  have hzero (i : Fin (k + 1)) :
      ∀ᵐ X ∂(dvCoalescedBridge (k + 1) T hT :
        Measure (Fin (k + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ))), X i u = 0 := by
    filter_upwards [dvCoalescedBridge_ae_endpoints (k + 1) T hT i] with X hX
    cases right
    · simpa only [u, Bool.false_eq_true, ite_false] using hX.1
    · simpa only [u, ite_true] using hX.2
  cases upper
  · simp only [Bool.false_eq_true, ite_false, ProbabilityMeasure.toMeasure_map]
    have hz : (fun X : Fin (k + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => -X 0 u) =ᵐ[
        (dvCoalescedBridge (k + 1) T hT : Measure _)] (fun _ => (0 : ℝ)) :=
      (hzero 0).mono fun X hX => by simp only [hX, neg_zero]
    rw [Measure.map_congr hz,
      Measure.map_const]
    simp
  · simp only [ite_true, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_congr (hzero (Fin.last k)), Measure.map_const]
    simp

/-- Scaling of a signed readout, including the two zero pins, in
Dauvergne–Virág (18). -/
theorem dvCoalescedBridge_signed_eval_map_all (k : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) (upper : Bool) :
    (if upper then (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k) u)
      else (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0 u) : ProbabilityMeasure ℝ).toMeasure
        =
    (brownianChamberEntranceMeasure (k + 1) 1).map
      (fun x => Real.sqrt ((u : ℝ) * (T - u) / T) * x.val (Fin.last k)) := by
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (k + 1) 1) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
  by_cases hu : (u : ℝ) = 0
  · have he : u = ⟨0, le_rfl, hT.le⟩ := Subtype.ext hu
    subst u
    simpa only [Bool.false_eq_true, ite_false, Subtype.coe_mk, zero_mul, zero_div, Real.sqrt_zero,
      Measure.map_const,
      measure_univ, one_smul] using dvCoalescedBridge_signed_endpoint_map k T hT upper false
  · by_cases huT : (u : ℝ) = T
    · have he : u = ⟨T, T.coe_nonneg, le_rfl⟩ := Subtype.ext huT
      subst u
      simpa only [ite_true, Subtype.coe_mk, sub_self, mul_zero, zero_div, Real.sqrt_zero, zero_mul,
        Measure.map_const, measure_univ, one_smul] using
        dvCoalescedBridge_signed_endpoint_map k T hT upper true
    · exact dvCoalescedBridge_signed_eval_map k T hT u
        (lt_of_le_of_ne u.property.1 (Ne.symm hu)) (lt_of_le_of_ne u.property.2 huT) upper

/-- For all times, the independent signed bridge readouts have the
scaled product law in Dauvergne–Virág (18). -/
theorem dvCoalescedBridge_signed_sum_map (k l : ℕ) (T q : ℝ≥0)
    (hT : (0 : ℝ) < T) (hq : (0 : ℝ) < q)
    (u : Icc (0 : ℝ) (T : ℝ)) (v : Icc (0 : ℝ) (q : ℝ))
    (a : ℝ) (sign₁ sign₂ : Bool) :
    let D := if sign₁ then (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k) u)
      else (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0 u)
    let C := if sign₂ then (dvCoalescedBridge (l + 1) q hq).map (fun X => X (Fin.last l) v)
      else (dvCoalescedBridge (l + 1) q hq).map (fun X => -X 0 v)
    ((D : Measure ℝ).prod (C : Measure ℝ)).map (fun p => a * p.1 + p.2) =
      ((brownianChamberEntranceMeasure (k + 1) 1).prod
        (brownianChamberEntranceMeasure (l + 1) 1)).map
        (fun p => (a * Real.sqrt ((u : ℝ) * (T - u) / T)) * p.1.val (Fin.last k) +
          Real.sqrt ((v : ℝ) * (q - v) / q) * p.2.val (Fin.last l)) := by
  intro D C
  have hD := dvCoalescedBridge_signed_eval_map_all k T hT u sign₁
  have hC := dvCoalescedBridge_signed_eval_map_all l q hq v sign₂
  change (D : Measure ℝ) = _ at hD
  change (C : Measure ℝ) = _ at hC
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (k + 1) 1) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (l + 1) 1) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure _ _ (by norm_num)
  have hfk : Measurable (fun x : BrownianChamber (k + 1) =>
      Real.sqrt ((u : ℝ) * (T - u) / T) * x.val (Fin.last k)) :=
    measurable_const.mul ((measurable_pi_apply _).comp measurable_subtypeVal)
  have hfl : Measurable (fun x : BrownianChamber (l + 1) =>
      Real.sqrt ((v : ℝ) * (q - v) / q) * x.val (Fin.last l)) :=
    measurable_const.mul ((measurable_pi_apply _).comp measurable_subtypeVal)
  rw [hD, hC, Measure.map_prod_map _ _ hfk hfl,
    Measure.map_map (by fun_prop) (hfk.prodMap hfl)]
  congr 1
  funext p
  simp only [Function.comp_def, Prod.map]
  ring

/-- The upper signed comparator pair in Dauvergne–Virág (17)–(18) has the
time-one entrance product law. The first factor is the reflected bottom of
the complementary block; the second is the top of the lower block. -/
theorem dv_conditioned_upper_comparator_map {n : ℕ} (r : Fin (n + 1))
    (T q : ℝ≥0) (hT : (0 : ℝ) < T) (hq : (0 : ℝ) < q)
    (u : Icc (0 : ℝ) (T : ℝ)) (w : Icc (0 : ℝ) (q : ℝ)) (a : ℝ) :
    (((((dvCoalescedBridge (r.rev.val + 1) T hT).map (fun X => -X 0 u) : ProbabilityMeasure ℝ) :
      Measure ℝ).prod
      (((dvCoalescedBridge (r.val + 1) q hq).map (fun X => X (Fin.last r.val) w) :
        ProbabilityMeasure ℝ) : Measure ℝ)).map
        (fun p => a * p.1 + p.2)) =
      ((brownianChamberEntranceMeasure (r.rev.val + 1) 1).prod
        (brownianChamberEntranceMeasure (r.val + 1) 1)).map
        (fun p => (a * Real.sqrt ((u : ℝ) * (T - u) / T) * p.1.val (Fin.last r.rev.val)) +
          Real.sqrt ((w : ℝ) * (q - w) / q) * p.2.val (Fin.last r.val)) := by
  simpa only [Bool.false_eq_true, ite_false, ite_true] using
    (dvCoalescedBridge_signed_sum_map r.rev.val r.val T q hT hq u w a false true)

/-- The lower signed comparator pair in Dauvergne–Virág (17)–(18) has the
time-one entrance product law. The first factor is the top of the lower
block; the second is the reflected bottom of the complementary block. -/
theorem dv_conditioned_lower_comparator_map {n : ℕ} (r : Fin (n + 1))
    (T q : ℝ≥0) (hT : (0 : ℝ) < T) (hq : (0 : ℝ) < q)
    (u : Icc (0 : ℝ) (T : ℝ)) (w : Icc (0 : ℝ) (q : ℝ)) (a : ℝ) :
    (((((dvCoalescedBridge (r.val + 1) T hT).map (fun X => X (Fin.last r.val) u) :
      ProbabilityMeasure ℝ) : Measure ℝ).prod
      (((dvCoalescedBridge (r.rev.val + 1) q hq).map (fun X => -X 0 w) : ProbabilityMeasure ℝ) :
        Measure ℝ)).map
        (fun p => a * p.1 + p.2)) =
      ((brownianChamberEntranceMeasure (r.val + 1) 1).prod
        (brownianChamberEntranceMeasure (r.rev.val + 1) 1)).map
        (fun p => (a * Real.sqrt ((u : ℝ) * (T - u) / T) * p.1.val (Fin.last r.val)) +
          Real.sqrt ((w : ℝ) * (q - w) / q) * p.2.val (Fin.last r.rev.val)) := by
  simpa only [ite_true, Bool.false_eq_true, ite_false] using
    (dvCoalescedBridge_signed_sum_map r.val r.rev.val T q hT hq u w a true false)


end PathLaws.DL
