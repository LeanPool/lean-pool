/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ExponentialProductTilt

/-! # Brownian rectangle likelihood -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws.DL

/-- The rectangle value and its full vertical boundary sum, read on the same
input pair (`eq:BDPstatdecomp`, `eq:BDPstatcoupling`). -/
noncomputable def rateOneRectangleJointReadout (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) : ℝ × ℝ :=
  (rateOneRectangleValue n T eg, ∑ i : Fin n.val, eg.1 i)

/-- The paired rectangle readout is measurable (`eq:BDPstatcoupling`). -/
theorem measurable_rateOneRectangleJointReadout (n : ℕ+) (T : ℝ≥0) :
    Measurable (rateOneRectangleJointReadout n T) :=
  (measurable_rateOneRectangleValue n T).prodMk
    (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst))

/-- The product of the actual Brownian path marginals in forward rectangle
order (`eq:BDPstatcoupling`). -/
noncomputable def rectangleBrownianInputLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) :
    Measure (Fin (n.val + 1) → C(ℝ≥0, ℝ)) :=
  Measure.pi (fun i => P.map (fun M => rectangleBrownianInput M i))

/-- The joint rectangle and vertical-sum law at horizontal drift one and
vertical rate `b` (Brownian tail route, Step 1; EJS `PLMId`). -/
noncomputable def mixedRectangleJointLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) (T : ℝ≥0) (b : ℝ) :
    Measure (ℝ × ℝ) :=
  ((Measure.pi (fun _ : Fin n.val => expMeasure b)).prod
    (rectangleBrownianInputLaw n P)).map (rateOneRectangleJointReadout n T)

/-- The actual Brownian path marginal laws give a probability measure on the
finite Brownian input family (`eq:BDPstatcoupling`). -/
theorem isProbabilityMeasure_rectangleBrownianInputLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    IsProbabilityMeasure (rectangleBrownianInputLaw n P) := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  -- Each path marginal is the pushforward by an a.e. measurable Brownian path.
  have hm (i : Fin (n.val + 1)) :=
    PathLaws.brownian_continuousPath_aemeasurable P _ (hG i)
  have (i : Fin (n.val + 1)) :
      IsProbabilityMeasure (P.map (fun M => rectangleBrownianInput M i)) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable (hm i) MeasurableSet.univ]
    exact measure_univ
  unfold rectangleBrownianInputLaw
  infer_instance

/-- At rate one the paired law is the actual stationary rectangle together
with its full vertical boundary sum (`eq:BDPstatdecomp`, `eq:BDPstatcoupling`). -/
theorem mixedRectangleJointLaw_one_eq_map (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) :
    mixedRectangleJointLaw n P T 1 =
      P.map (fun M => ((T : ℝ) + StationaryOCY.L M (-(T : ℝ)) 0 -
        M.val (Fin.last n.val) 0, ∑ i : Fin n.val, boundaryIncrement i M)) := by
  obtain ⟨_, _, hG, hlaw⟩ := rectangle_input_law n P hB hind
  -- The coordinate laws provide the guard for the complete original input pair.
  have hEm : AEMeasurable (fun M i => boundaryIncrement i M) P :=
    AEMeasurable.of_eval fun i =>
      ((boundaryIncrement_independent_hasLaw n P hB hind).2 i).aemeasurable
  have hGm : AEMeasurable (fun M i => rectangleBrownianInput M i) P :=
    AEMeasurable.of_eval fun i =>
      PathLaws.brownian_continuousPath_aemeasurable P _ (hG i)
  -- Compose the paired readout before using the pointwise rectangle identity.
  unfold mixedRectangleJointLaw rectangleBrownianInputLaw
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable
    (measurable_rateOneRectangleJointReadout n T).aemeasurable (hEm.prodMk hGm)]
  congr 1
  funext M
  exact Prod.ext (rateOneRectangleValue_eq n T M) rfl

/-- Changing only the independent vertical exponential rates transports the
joint law with density determined by the full vertical sum (EJS `PLMId`,
Radon–Nikodym step; Brownian tail route, Step 1). -/
theorem mixedRectangleJointLaw_withDensity (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) (b : ℝ) (hb : 0 < b) :
    mixedRectangleJointLaw n P T b =
      (mixedRectangleJointLaw n P T 1).withDensity (fun z : ℝ × ℝ =>
        ENNReal.ofReal (b ^ n.val * Real.exp ((1 - b) * z.2))) := by
  have := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  let μ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (rectangleBrownianInputLaw n P)
  let J := rateOneRectangleJointReadout n T
  let d : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (b ^ n.val * Real.exp ((1 - b) * z.2))
  have hJ : Measurable J := measurable_rateOneRectangleJointReadout n T
  have hd : Measurable d := by fun_prop
  have he : Measurable (fun e : Fin n.val → ℝ =>
      ENNReal.ofReal (b ^ n.val * Real.exp ((1 - b) * ∑ i, e i))) := by fun_prop
  -- Tilt the exponential product while retaining the same Brownian factor.
  have hinput : (Measure.pi (fun _ : Fin n.val => expMeasure b)).prod
      (rectangleBrownianInputLaw n P) = μ.withDensity (fun eg => d (J eg)) := by
    rw [PathLaws.exponentialProduct_withDensity n.val 1 b (by norm_num) hb]
    simp only [div_one]
    exact prod_withDensity_left he
  change (((Measure.pi (fun _ : Fin n.val => expMeasure b)).prod
    (rectangleBrownianInputLaw n P)).map J) = (μ.map J).withDensity d
  rw [hinput]
  -- Test against measurable nonnegative functions: the input density factors
  -- through the second coordinate of the paired readout.
  apply Measure.ext_of_lintegral
  intro f hf
  have hdJ : Measurable (fun eg => d (J eg)) := hd.comp hJ
  have hfJ : Measurable (fun eg => f (J eg)) := hf.comp hJ
  have hdf : Measurable (d * f) := hd.mul hf
  rw [lintegral_map hf hJ,
    lintegral_withDensity_eq_lintegral_mul _ hdJ hfJ,
    lintegral_withDensity_eq_lintegral_mul _ hd hf,
    lintegral_map hdf hJ]
  rfl

/-- The likelihood identity gives absolute continuity on the joint output
carrier for every positive vertical rate (EJS `PLMId`). -/
theorem mixedRectangleJointLaw_absolutelyContinuous (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) (b : ℝ) (hb : 0 < b) :
    mixedRectangleJointLaw n P T b ≪ mixedRectangleJointLaw n P T 1 := by
  rw [mixedRectangleJointLaw_withDensity n P hB hind T b hb]
  exact withDensity_absolutelyContinuous _ _

/-- On an event bounding the full vertical sum by `R`, the joint likelihood
is bounded uniformly, with the rectangle coordinate unrestricted
(Brownian tail route, Step 1; EJS `PLMId`). -/
theorem mixedRectangleJointLaw_restrict_le (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T R : ℝ≥0) (b : ℝ) (hb : 0 < b) :
    (mixedRectangleJointLaw n P T b).restrict (Prod.snd ⁻¹' Set.Icc (0 : ℝ) (R : ℝ)) ≤
      ENNReal.ofReal (b ^ n.val * Real.exp (max (1 - b) 0 * (R : ℝ))) •
        (mixedRectangleJointLaw n P T 1).restrict
          (Prod.snd ⁻¹' Set.Icc (0 : ℝ) (R : ℝ)) := by
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.Icc (0 : ℝ) (R : ℝ)
  have hA : MeasurableSet A := measurable_snd measurableSet_Icc
  -- Bound the exponent for either sign of 1-b, including zero endpoints.
  have hbound (z : ℝ × ℝ) (hz : z ∈ A) :
      ENNReal.ofReal (b ^ n.val * Real.exp ((1 - b) * z.2)) ≤
        ENNReal.ofReal (b ^ n.val * Real.exp (max (1 - b) 0 * (R : ℝ))) := by
    have hexp : (1 - b) * z.2 ≤ max (1 - b) 0 * (R : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.1).trans
        (mul_le_mul_of_nonneg_left hz.2 (le_max_right _ _))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp) (pow_nonneg hb.le _))
  -- Restrict first, then compare the density to its constant bound.
  rw [mixedRectangleJointLaw_withDensity n P hB hind T b hb,
    restrict_withDensity hA, ← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem hA).mono hbound)

end PathLaws.DL

end
