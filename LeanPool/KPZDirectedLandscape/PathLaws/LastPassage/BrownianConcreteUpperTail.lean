/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMixedRectangleMGF
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBalancedUpperTail

/-! # Brownian concrete upper tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

private theorem exp_ae_nonneg (b : ℝ) : ∀ᵐ t ∂expMeasure b, 0 ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure b (Set.Iio 0) = 0
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem bulk_le_rectangle (n : ℕ+) (a : ℝ) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)))
    (he : 0 ≤ eg.1 ⟨0, n.pos⟩) :
    lastPassage (rateOneVerticalProfiles n eg.2 ⟨n.val - 1, by omega⟩)
      (horizontalInterval T T.val_nonneg) ≤ rateRectangleValue n a T eg := by
  classical
  let q : {q : Fin (n.val + 1) // q < Fin.last n.val} :=
    ⟨⟨n.val - 1, by omega⟩, by simp only [Fin.lt_def, Fin.val_last]; have := n.pos; omega⟩
  have hp : rateOneVerticalProfiles n (rectangleDriftInputs n a eg.2) q.val =
      rateOneVerticalProfiles n eg.2 q.val := by
    funext j
    simp only [rateOneVerticalProfiles, rectangleDriftInputs]
    have hi : (⟨n.val - q.val.val + j.val, by omega⟩ : Fin (n.val + 1)) ≠ 0 := by
      simp only [Fin.ne_iff_vne, Fin.val_zero]
      dsimp [q]
      omega
    simp only [hi, ite_false, add_zero]
  have hs : (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) =
      eg.1 ⟨0, n.pos⟩ := by
    have h : n.val - q.val.val = 1 := by dsimp [q]; omega
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro i _ hi
      exfalso
      apply hi
      apply Fin.ext
      have := i.isLt
      omega
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  have hb : BddAbove (insert
      (lastPassage (rateOneHorizontalProfiles n (rectangleDriftInputs n a eg.2))
        (horizontalInterval T T.val_nonneg))
      (Set.range (fun q : {q : Fin (n.val + 1) // q < Fin.last n.val} =>
        (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
          lastPassage (rateOneVerticalProfiles n (rectangleDriftInputs n a eg.2) q.val)
            (horizontalInterval T T.val_nonneg)))) := by
    exact (Set.finite_range _).insert _ |>.bddAbove
  have hbranch := le_csSup hb (Set.mem_insert_of_mem _ (Set.mem_range_self q))
  change _ ≤ rateOneRectangleValue n T (eg.1, rectangleDriftInputs n a eg.2)
  unfold rateOneRectangleValue
  rw [hs, hp] at hbranch
  exact (le_add_of_nonneg_left he).trans hbranch

/-- The exact optimized upper tail of the finite Brownian bulk, including
interval integrability (`cor:BDPLyapunov`). -/
theorem brownian_bulk_upper_tail (n : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let ν := rectangleBrownianInputLaw n P
    let L := fun g => lastPassage
      (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩) (horizontalInterval T T.val_nonneg)
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt ((n.val : ℝ) * T))))
      volume 0 x ∧
    ν.real {g | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤ L g} ≤
      Real.exp (-((1 / (T : ℝ)) * ∫ v in 0..x,
        Real.sqrt (v * (v + 4 * Real.sqrt ((n.val : ℝ) * T))))) := by
  classical
  let ν := rectangleBrownianInputLaw n P
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  by_cases hx0 : x = 0
  · subst x
    exact PathLaws.LastPassage.brownian_balanced_upper_tail_zero (μ := ν)
      (n.val : ℝ) T (fun g => lastPassage
        (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩) (horizontalInterval T T.val_nonneg))
  -- Choose the characteristic rates for the positive-displacement calculation.
  let q : Fin (n.val + 1) := ⟨n.val - 1, by omega⟩
  let L := fun g => lastPassage (rateOneVerticalProfiles n g q) (horizontalInterval T T.val_nonneg)
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hTr : 0 < (T : ℝ) := hT
  let θ := Real.sqrt (x * (x + 4 * Real.sqrt ((n.val : ℝ) * T))) / T
  let a := PathLaws.LastPassage.brownianLowerRate n.val T hn hTr θ
  let b := PathLaws.LastPassage.brownianUpperRate n.val T hn hTr θ
  have hr := PathLaws.LastPassage.brownian_rates_pos hn hTr θ
  have hd : b - a = θ := PathLaws.LastPassage.brownian_upperRate_sub_lowerRate hn hTr θ
  let E := Measure.pi (fun _ : Fin n.val => expMeasure b)
  let μ := E.prod ν
  have : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hr.2
  have : IsProbabilityMeasure E := by dsimp [E]; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  -- Read the finite bulk from the continuous row coordinates.
  have hL : Measurable L := by
    have hc : Continuous (fun g => rateOneVerticalProfiles n g q) := by
      apply continuous_pi
      intro j
      exact (ContinuousMap.continuous_precomp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
    exact (measurable_lastPassage_profiles _).comp hc.measurable
  -- The first exponential boundary weight is nonnegative almost surely.
  have he : ∀ᵐ eg ∂μ, 0 ≤ eg.1 ⟨0, n.pos⟩ := by
    have h := (measurePreserving_eval (fun _ : Fin n.val => expMeasure b)
      ⟨0, n.pos⟩).quasiMeasurePreserving.ae (exp_ae_nonneg b)
    exact measurePreserving_fst.quasiMeasurePreserving.ae h
  have hXY : (fun eg => L eg.2) ≤ᵐ[μ] rateRectangleValue n a T := by
    filter_upwards [he] with eg heg
    exact bulk_le_rectangle n a T eg heg
  -- The mixed rectangle has the accepted exact characteristic moment.
  have hm := integrable_integral_log_exp_rateRectangleValue n T a b hr.1 hr.2 P hB hind
  have hYint : Integrable (fun eg => Real.exp (θ * rateRectangleValue n a T eg)) μ := by
    simpa only [hd] using hm.1
  have hθ : 0 ≤ θ := (PathLaws.LastPassage.brownian_optimizer_characteristic hn hTr hx).1
  -- Domination transfers integrability to the bulk exponential.
  have hXint : Integrable (fun eg => Real.exp (θ * L eg.2)) μ := by
    apply hYint.mono_nonneg ((measurable_const.mul (hL.comp
      measurable_snd)).exp.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
    · filter_upwards [hXY] with eg h
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)
  have hmgf : mgf (rateRectangleValue n a T) μ θ ≤
      Real.exp (PathLaws.LastPassage.brownianShapeCumulant n.val T hn hTr θ) := by
    unfold mgf
    change (∫ eg, Real.exp (θ * rateRectangleValue n a T eg) ∂μ) ≤
      Real.exp ((T : ℝ) / 2 * (b ^ 2 - a ^ 2) + (n.val : ℝ) * Real.log (b / a))
    rw [← hd]
    exact le_of_eq hm.2.1
  -- Apply the optimized bound and project back to the Brownian law.
  have ht := PathLaws.LastPassage.brownian_balanced_upper_tail hn hTr hx hXY hXint hYint hmgf
  have hs : MeasurableSet {g | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤ L g} :=
    measurableSet_le measurable_const hL
  have hmap : μ.real {eg | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤ L eg.2} =
      ν.real {g | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤ L g} := by
    unfold Measure.real
    rw [← (measurePreserving_snd (μ := E) (ν := ν)).map_eq, Measure.map_apply measurable_snd hs]
    rfl
  exact ⟨ht.1, by rw [← hmap]; exact ht.2⟩

/-- The quadratic finite Brownian bulk upper tail (`cor:BDPfinitenbound`). -/
theorem brownian_bulk_upper_tail_quadratic (n : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    (rectangleBrownianInputLaw n P).real {g | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤
      lastPassage (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩)
        (horizontalInterval T T.val_nonneg)} ≤ Real.exp (-(x ^ 2 / (2 * (T : ℝ)))) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hTr : 0 < (T : ℝ) := hT
  -- Compare the exact integral exponent with the explicit rate bound.
  have ht := (brownian_bulk_upper_tail n T hT x hx P hB hind).2
  have hr := PathLaws.LastPassage.brownian_optimized_exponent_ge_quadratic hn hTr hx
  rw [(PathLaws.LastPassage.brownian_optimizer_identity hn hTr hx).2] at hr
  exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg hr))

/-- The three-halves finite Brownian bulk upper tail (`cor:BDPfinitenbound`). -/
theorem brownian_bulk_upper_tail_three_halves (n : ℕ+) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    (rectangleBrownianInputLaw n P).real {g | 2 * Real.sqrt ((n.val : ℝ) * T) + x ≤
      lastPassage (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩)
        (horizontalInterval T T.val_nonneg)} ≤
      Real.exp (-((4 / 3 : ℝ) * (n.val : ℝ) ^ ((1 : ℝ) / 4) *
        (T : ℝ) ^ (-(3 : ℝ) / 4) * x ^ ((3 : ℝ) / 2))) := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hTr : 0 < (T : ℝ) := hT
  -- Compare the exact integral exponent with the explicit rate bound.
  have ht := (brownian_bulk_upper_tail n T hT x hx P hB hind).2
  have hr := PathLaws.LastPassage.brownian_optimized_exponent_ge_three_halves hn hTr hx
  rw [(PathLaws.LastPassage.brownian_optimizer_identity hn hTr hx).2] at hr
  exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg hr))

end PathLaws.DL
