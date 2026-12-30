/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianModerateLowerTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianStationaryIncrementGaussian

/-! The full lower tail of the finite Brownian bulk, Brownian tail route Step 4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- Each rectangle Brownian row has its standard increment law (Brownian tail
route, Step 4). -/
theorem rectangle_brownian_row_increment_law (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (i : Fin (n.val + 1)) (T : ℝ≥0) :
    HasLaw (fun g => g i T - g i 0) (gaussianReal 0 T) (rectangleBrownianInputLaw n P) := by
  obtain ⟨_, _, hG, hj⟩ := rectangle_input_law n P hB hind
  have hm := AEMeasurable.of_eval fun j => brownian_continuousPath_aemeasurable P _ (hG j)
  have hEm := AEMeasurable.of_eval fun j =>
    ((boundaryIncrement_independent_hasLaw n P hB hind).2 j).aemeasurable
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hl : HasLaw (fun M j => rectangleBrownianInput M j) (rectangleBrownianInputLaw n P) P := by
    refine ⟨hm, ?_⟩
    have hs := congrArg (fun μ => μ.map Prod.snd) hj
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hEm.prodMk hm), Measure.map_snd_prod, measure_univ, one_smul] at hs
    exact hs
  have hv : nnDist (T : ℝ) ((0 : ℝ≥0) : ℝ) = T := by
    apply NNReal.eq
    rw [coe_nnDist, Real.dist_eq, NNReal.coe_zero, sub_zero]
    exact abs_of_nonneg (NNReal.coe_nonneg T)
  have hi : HasLaw (fun M => rectangleBrownianInput M i T - rectangleBrownianInput M i 0)
      (gaussianReal 0 T) P := by
    convert! (hG i).hasLaw_sub T 0 using 1
    exact congrArg (gaussianReal 0) hv.symm
  have hmeas : Measurable (fun g : Fin (n.val + 1) → C(ℝ≥0, ℝ) => g i T - g i 0) := by
    exact ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i))
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← hl.map_eq, AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hl.aemeasurable]
  exact hi.map_eq

private theorem first_row_le_lastPassage {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) : f 0 xy.val.2 - f 0 xy.val.1 ≤ lastPassage f xy := by
  classical
  -- All jumps occur at the terminal endpoint, including repeated jumps.
  let γ : jumpSimplex k xy := ⟨fun _ => xy.val.2,
    ⟨⟨fun _ => xy.property, fun _ => le_rfl⟩, fun _ _ _ => le_rfl⟩⟩
  have hend (i : Fin (k + 1)) :
      Fin.snoc (α := fun _ => ℝ) γ.val xy.val.2 i = xy.val.2 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ j
  have hlength : pathLength f xy γ = f 0 xy.val.2 - f 0 xy.val.1 := by
    unfold pathLength PathLaws.Simplex.withEndpoints
    simp only [Fin.cons_succ, hend]
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ, hend,
      sub_self, Finset.sum_const_zero, add_zero]
  rw [← hlength]
  exact le_csSup (pathLength_range_compact_bounded_ordinary f xy).2.2.1
    (Set.mem_range_self γ)

/-- The full one-point lower-tail bound at time n, including both cutoffs
and one row (Brownian tail route, Step 4; `eq:BDPstatcoupling`). -/
theorem brownian_bulk_lower_tail (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 ≤ m) :
    let N := (n.val : ℝ)
    let T := (n.val : ℝ≥0)
    let ν := rectangleBrownianInputLaw n P
    let L := fun g => lastPassage
      (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩) (horizontalInterval T T.val_nonneg)
    ν.real {g | L g ≤ 2 * N - m * N ^ ((1 : ℝ) / 3)} ≤
      8 * Real.exp (-(m ^ ((3 : ℝ) / 2) / (512 * (128 * 32^3)))) := by
  classical
  intro N T ν L
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hn := n.pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  let c := N ^ ((1 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hN _
  have hc3 : c ^ 3 = N := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hc2 : N ^ ((2 : ℝ) / 3) = c ^ 2 := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have power (u : ℝ) (hu : 0 ≤ u) : u ^ ((3 : ℝ) / 2) = (Real.sqrt u) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu]
    norm_num
  let m₀ := N ^ ((2 : ℝ) / 3) / 16
  have hm₀ : 0 ≤ m₀ := by dsimp [m₀]; positivity
  have hs₀ : Real.sqrt m₀ = c / 4 := by
    apply (Real.sqrt_eq_iff_eq_sq hm₀ (by positivity)).mpr
    dsimp [m₀]; rw [hc2]; ring
  have hcut : Real.sqrt m₀ * N ^ ((2 : ℝ) / 3) ≤ N / 4 := by
    rw [hs₀, hc2, ← hc3]
    exact le_of_eq (by ring)
  -- The bulk event is Borel: continuous row extraction followed by the supremum.
  have hL : Measurable L := by
    have hc' : Continuous (fun g => rateOneVerticalProfiles n g
        ⟨n.val - 1, by omega⟩) := by
      apply continuous_pi
      intro j
      exact (ContinuousMap.continuous_precomp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
    exact (measurable_lastPassage_profiles _).comp hc'.measurable
  have _hevent : MeasurableSet {g | L g ≤ 2 * N - m * c} :=
    measurableSet_le hL measurable_const
  by_cases hsmall : m ≤ m₀
  · -- The moderate range includes the cutoff equality.
    have hmoderate := brownian_bulk_moderate_lower_tail n P hB hind m hm
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsmall)
        (Real.rpow_nonneg hN.le _)).trans hcut)
    exact hmoderate.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hy := Real.rpow_nonneg hm ((3 : ℝ) / 2)
      linarith only [hy])) (by norm_num))
  by_cases hmiddle : m ≤ 4 * N ^ ((2 : ℝ) / 3)
  · -- Freeze the moderate estimate at m₀ and enlarge its exponent by 512.
    have hmoderate := brownian_bulk_moderate_lower_tail n P hB hind m₀ hm₀ hcut
    have hincl : ν.real {g | L g ≤ 2 * N - m * c} ≤
        ν.real {g | L g ≤ 2 * N - m₀ * c} := by
      refine measureReal_mono (fun g hg => ?_)
      change L g ≤ 2 * N - m₀ * c
      exact hg.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hc.le) _)
    have h64 : m ≤ 64 * m₀ := by dsimp [m₀]; linarith only [hmiddle]
    have hs : Real.sqrt m ≤ 8 * Real.sqrt m₀ := by
      have hsq := Real.sq_sqrt hm
      have hsq₀ := Real.sq_sqrt hm₀
      have hnonneg := Real.sqrt_nonneg m
      have hnonneg₀ := Real.sqrt_nonneg m₀
      nlinarith only [h64, hsq, hsq₀, hnonneg, hnonneg₀]
    have hp : m ^ ((3 : ℝ) / 2) ≤ 512 * m₀ ^ ((3 : ℝ) / 2) := by
      rw [power m hm, power m₀ hm₀]
      calc
        _ ≤ (8 * Real.sqrt m₀) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg m) hs 3
        _ = _ := by ring
    exact (hincl.trans hmoderate).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp]))
        (by norm_num))
  -- Beyond the second cutoff, one positive row suffices.
  have hfar : 4 * c ^ 2 ≤ m := by rw [← hc2]; exact le_of_not_ge hmiddle
  let i : Fin (n.val + 1) := ⟨1, by omega⟩
  have hrow (g) : g i T - g i 0 ≤ L g := by
    have h := first_row_le_lastPassage
      (rateOneVerticalProfiles n g ⟨n.val - 1, by omega⟩) (horizontalInterval T T.val_nonneg)
    convert h using 1
    simp only [rateOneVerticalProfiles, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, horizontalInterval, Real.toNNReal_coe,
      Real.toNNReal_zero]
    congr 3 <;> apply Fin.ext <;> dsimp [i] <;> omega
  let x := m * c - 2 * N
  have hxhalf : m * c / 2 ≤ x := by
    dsimp [x]
    rw [← hc3]
    nlinarith only [mul_le_mul_of_nonneg_right hfar hc.le]
  have hx : 0 ≤ x := (by positivity : 0 ≤ m * c / 2).trans hxhalf
  have hlaw := rectangle_brownian_row_increment_law n P hB hind i T
  have hgauss := (measure_tails_le_of_hasLaw_gaussianReal hlaw
    (show 0 < T by dsimp [T]; exact_mod_cast n.pos) x hx).2
  have hincl : ν.real {g | L g ≤ 2 * N - m * c} ≤
      ν.real {g | g i T - g i 0 ≤ -x} := by
    refine measureReal_mono (fun g hg => ?_)
    change L g ≤ 2 * N - m * c at hg
    exact (hrow g).trans (by dsimp [x]; linarith only [hg])
  have hsfar : 2 * c ≤ Real.sqrt m := by
    have hs := Real.sq_sqrt hm
    have hspos := Real.sqrt_nonneg m
    nlinarith only [hfar, hs, hspos, hc]
  have hrate : m ^ ((3 : ℝ) / 2) / 4 ≤ x ^ 2 / (2 * N) := by
    have hs := Real.sq_sqrt hm
    have hspos := Real.sqrt_nonneg m
    have hpow := power m hm
    have hstep : m ^ ((3 : ℝ) / 2) / 4 ≤ m ^ 2 / (8 * c) := by
      rw [hpow]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < 8 * c)).mpr
      conv_rhs => rw [← hs]
      nlinarith only [mul_nonneg (pow_nonneg hspos 3) (sub_nonneg.mpr hsfar)]
    apply hstep.trans
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * c) (by positivity : 0 < 2 * N)).mpr
    rw [← hc3]
    have hsq := mul_nonneg (sub_nonneg.mpr hxhalf)
      (by positivity : 0 ≤ x + m * c / 2)
    nlinarith only [mul_nonneg hsq hc.le]
  calc
    _ ≤ Real.exp (-(x ^ 2) / (2 * N)) := hincl.trans hgauss
    _ ≤ Real.exp (-(m ^ ((3 : ℝ) / 2) / (512 * (128 * 32^3)))) := by
      apply Real.exp_le_exp.mpr
      have hy := Real.rpow_nonneg hm ((3 : ℝ) / 2)
      rw [neg_div]
      apply neg_le_neg
      exact (show m ^ ((3 : ℝ) / 2) / (512 * (128 * 32^3)) ≤
        m ^ ((3 : ℝ) / 2) / 4 by linarith only [hy]).trans hrate
    _ ≤ _ := by nlinarith only [Real.exp_pos (-(m ^ ((3 : ℝ) / 2) / (512 * (128 * 32^3))))]
end PathLaws.DL
