/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteOptimizerInteriorJumps
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDifferencePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux

/-! # Brownian optimizer interior jumps -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- The normalized differences of the forward and reversed increments of two
independent two-sided Brownian rows are standard Brownian motions. This is the
adjacent-row normalization used in DOV L:close-not-dj. -/
theorem brownian_adjacent_increment_differences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B D : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P)
    (hD : IsTwoSidedBrownianReal D P) (hi : IndepFun B D P) (a : ℝ) :
    IsBrownianReal (fun t ω => brownianDifferencePath
      (forwardIncrementHalfPath a (B ω)) (forwardIncrementHalfPath a (D ω)) t) P ∧
    IsBrownianReal (fun t ω => brownianDifferencePath
      (reversedIncrementHalfPath a (B ω)) (reversedIncrementHalfPath a (D ω)) t) P := by
  -- Independent row paths remain independent after deterministic reanchoring.
  have hf : Continuous (forwardIncrementHalfPath a) :=
    continuous_forwardIncrementHalfPath a
  have hr : Continuous (reversedIncrementHalfPath a) :=
    continuous_reversedIncrementHalfPath a
  have hbi := hB.independent_increment_half_paths a
  have hdi := hD.independent_increment_half_paths a
  -- The accepted normalized difference law applies separately in each direction.
  exact ⟨brownianDifferencePath_isBrownianReal hbi.1 hdi.1 (hi.comp hf.measurable hf.measurable),
    brownianDifferencePath_isBrownianReal hbi.2.1 hdi.2.1 (hi.comp hr.measurable hr.measurable)⟩

/-- Almost surely, a standard Brownian path is strictly positive somewhere on
`[0,T]` for each `T > 0`; this is the Brownian input used at DOV C:airy-facts
and L:close-not-dj. -/
theorem brownian_positive_on_interval
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ w ∂W.toMeasure, ∃ t ≤ T, 0 < w t := by
  classical
  let E : ℕ → Set C(ℝ≥0, ℝ) := fun n =>
    {w | ∃ t ≤ T, 1 / ((n : ℝ) + 1) ≤ w t}
  let F : ℕ → Set C(ℝ≥0, ℝ) := fun n =>
    {w | 1 / ((n : ℝ) + 1) ≤ w T}
  have hlev (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hlevel_mono : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hE : Monotone E := by
    intro n m hnm w hw
    obtain ⟨t, ht, hw⟩ := hw
    exact ⟨t, ht, (hlevel_mono hnm).trans hw⟩
  have hF : Monotone F := by
    intro n m hnm w hw
    exact (hlevel_mono hnm).trans hw
  have hEU : (⋃ n, E n) = {w | ∃ t ≤ T, 0 < w t} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, hw⟩
      exact ⟨t, ht, (hlev n).trans_le hw⟩
    · rintro ⟨t, ht, hw⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw
      exact ⟨n, t, ht, hn.le⟩
  have hFU : (⋃ n, F n) = {w | 0 < w T} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hw⟩
      exact (hlev n).trans_le hw
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw
      exact ⟨n, hn.le⟩
  -- Reflection at positive levels and continuity from below give the hit mass.
  have hreflect (n : ℕ) : W.toMeasure (E n) = 2 * W.toMeasure (F n) :=
    brownian_reflection_principle_provider W hW T hT _ (hlev n)
  have he := tendsto_measure_iUnion_atTop (μ := W.toMeasure) hE
  have hf := tendsto_measure_iUnion_atTop (μ := W.toMeasure) hF
  have hmass : W.toMeasure {w | ∃ t ≤ T, 0 < w t} =
      2 * W.toMeasure {w | 0 < w T} := by
    rw [← hEU, ← hFU]
    apply tendsto_nhds_unique he
    convert ENNReal.Tendsto.const_mul (a := 2) hf (Or.inr (by simp)) using 1
    funext n
    exact hreflect n
  -- Symmetry and the zero atom make the positive terminal mass exactly one half.
  have hnull : W.toMeasure {w | w T = 0} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (ne_of_gt hT)
    rw [(hW.hasLaw_eval T).measure_eq (p := fun x => x = 0) measurableSet_eq]
    exact measure_singleton 0
  have hsym : W.toMeasure {w | 0 ≤ w T} = W.toMeasure {w | w T ≤ 0} := by
    have hp := hW.hasLaw_eval T
    have hn := gaussianReal_neg hp
    calc
      _ = (gaussianReal 0 T) {x | 0 ≤ x} := hp.measure_eq measurableSet_Ici
      _ = _ := by simpa only [neg_zero, Pi.neg_apply, neg_nonneg] using
        (hn.measure_eq (p := fun x : ℝ => 0 ≤ x) measurableSet_Ici).symm
  have hnozero : ∀ᵐ w ∂W.toMeasure, w T ≠ 0 := by
    simpa only [ae_iff, Classical.not_not] using hnull
  have hpos : W.toMeasure {w | 0 < w T} = W.toMeasure {w | 0 ≤ w T} := by
    apply measure_congr
    filter_upwards [hnozero] with w hw
    change (0 < w T) = (0 ≤ w T)
    exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hw)⟩
  have hsum := measure_add_measure_compl (μ := W.toMeasure) (s := {w : C(ℝ≥0, ℝ) | 0 < w T})
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))
  have hall : W.toMeasure {w | ∃ t ≤ T, 0 < w t} = 1 := by
    rw [hmass, two_mul]
    have hs : W.toMeasure {w | 0 < w T} = W.toMeasure {w | w T ≤ 0} := hpos.trans hsym
    rw [hs]
    simpa only [Set.compl_ofPred, not_lt, measure_univ, hs] using hsum
  exact ae_iff.mpr (by
    have hmeas : MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ t ≤ T, 0 < w t} := by
      rw [← hEU]
      apply MeasurableSet.iUnion
      intro n
      obtain ⟨τ, hτ, _, hhit, _⟩ := exists_capped_level_stop T _ hT (hlev n)
      exact hτ.measurableSpace_le _ hhit
    have hc := measure_compl hmeas (measure_ne_top W.toMeasure _)
    rw [hall] at hc
    change W.toMeasure {w : C(ℝ≥0, ℝ) | ∃ t ≤ T, 0 < w t}ᶜ = 0
    simpa using hc)

/-- Almost surely, a standard Brownian path takes positive values arbitrarily
near zero, the Brownian input used at DOV C:airy-facts and L:close-not-dj. -/
theorem brownian_positive_arbitrarily_near_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Ω → C(ℝ≥0, ℝ)) (hB : IsBrownianReal (fun t ω => B ω t) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ 0 < B ω t := by
  -- Transfer the fixed-duration statement to the continuous path law.
  have hm := brownian_continuousPath_aemeasurable P B hB
  let W : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P.map B, inferInstance⟩
  have hW := brownian_continuousPath_map P B hB
  let T : ℕ → ℝ≥0 := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hT (n : ℕ) : 0 < T n := by
    apply NNReal.coe_pos.mp
    change (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have hsmall (n : ℕ) : ∀ᵐ ω ∂P, ∃ t ≤ T n, 0 < B ω t := by
    exact ae_of_ae_map hm (brownian_positive_on_interval W hW (T n) (hT n))
  -- Intersect the countably many events and use the zero starting value.
  filter_upwards [ae_all_iff.mpr hsmall, hB.eval_zero_ae_eq_zero] with ω hω hzero
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht, hp⟩ := hω n
  have ht0 : 0 < t := by
    by_contra h
    have : t = 0 := le_antisymm (not_lt.mp h) (zero_le)
    subst t
    rw [hzero] at hp
    exact lt_irrefl _ hp
  have htR : (t : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    exact NNReal.coe_le_coe.mpr ht
  exact ⟨t, ht0, lt_of_le_of_lt htR hn, hp⟩

/-- For independent standard two-sided Brownian rows, every maximizing tuple
has all its jumps in the strict interval, as used in DOV L:close-not-dj. -/
theorem brownian_optimizer_jumps_interior
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (B : Ω → Fin (k + 1) → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (fun ω => B ω i) P)
    (hi : iIndepFun (fun i ω => B ω i) P)
    (xy : DL.TimeInterval) (hxy : xy.val.1 < xy.val.2) :
    ∀ᵐ ω ∂P, ∀ t : DL.jumpSimplex k xy,
      (∀ u : DL.jumpSimplex k xy, DL.pathLength (B ω) xy u ≤ DL.pathLength (B ω) xy t) →
      ∀ j : Fin k, xy.val.1 < t.val j ∧ t.val j < xy.val.2 := by
  classical
  let L (j : Fin k) (ω : Ω) := brownianDifferencePath
    (forwardIncrementHalfPath xy.val.1 (B ω j.castSucc))
    (forwardIncrementHalfPath xy.val.1 (B ω j.succ))
  let R (j : Fin k) (ω : Ω) := brownianDifferencePath
    (reversedIncrementHalfPath xy.val.2 (B ω j.succ))
    (reversedIncrementHalfPath xy.val.2 (B ω j.castSucc))
  -- Adjacent rows are independent; choose opposite orientations at the two ends.
  have hLR (j : Fin k) : IsBrownianReal (fun t ω => L j ω t) P ∧
      IsBrownianReal (fun t ω => R j ω t) P := by
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hleft := brownian_adjacent_increment_differences (hB j.castSucc) (hB j.succ)
      (hi.indepFun hne) xy.val.1
    have hright := brownian_adjacent_increment_differences (hB j.succ) (hB j.castSucc)
      (hi.indepFun hne.symm) xy.val.2
    exact ⟨hleft.1, hright.2⟩
  have hL (j : Fin k) := brownian_positive_arbitrarily_near_zero (L j) (hLR j).1
  have hR (j : Fin k) := brownian_positive_arbitrarily_near_zero (R j) (hLR j).2
  -- One common event works for all finitely many adjacent pairs and all optimizers.
  filter_upwards [ae_all_iff.mpr hL, ae_all_iff.mpr hR] with ω hωL hωR
  intro t hmax
  apply DL.optimizer_jumps_interior (B ω) xy hxy ?_ ?_ t hmax
  · intro j ε hε
    obtain ⟨r, hr, hrε, hp⟩ := hωL j ε hε
    refine ⟨xy.val.1 + r, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
      linarith
    · linarith
    · dsimp [L] at hp
      rw [brownianDifferencePath_apply, forwardIncrementHalfPath_apply,
        forwardIncrementHalfPath_apply] at hp
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hp' := (div_pos_iff_of_pos_right hs).mp hp
      dsimp [DL.gap]
      linarith
  · intro j ε hε
    obtain ⟨r, hr, hrε, hp⟩ := hωR j ε hε
    refine ⟨xy.val.2 - r, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
      linarith
    · linarith
    · dsimp [R] at hp
      rw [brownianDifferencePath_apply, reversedIncrementHalfPath_apply,
        reversedIncrementHalfPath_apply] at hp
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hp' := (div_pos_iff_of_pos_right hs).mp hp
      dsimp [DL.gap]
      linarith

end PathLaws

end
