/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Hit.LinearBoundary
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepHorizonLpp
import Mathlib.Topology.Instances.Rat

/-!
# Linear growth of the stationary horizon with exponential tails

DZ Lemma 3.10 uses that, with probability `> 1 - C e^{-cM}`, `|R_i(x) - R_i(0) - a_i x| < |x| + M`
for all `x`. Here (`tailStep_horizon_tail`): for slopes `a₁ < ⋯ < a_k` there are `α ≥ 0`, `C`,
`c > 0` such that for every `Λ > 0`,
`P[∃ i, R_i(0) ≠ 0 or ∃ x, R_i(x) > α|x| + Λ] ≤ C e^{-cΛ}` under `horizonLaw a`.

The Brownian input is the linear-boundary crossing bound
`P[∃ t ≥ 0, |W(t) - W(0)| ≥ Λ + ε t] ≤ 2 e^{-εΛ}` (`measure_crosses_linear_boundary_le`) on both
half-lines (time reversal), after removing the drift; the last-passage recursion then
propagates the linear growth (`tailStep_lpp_growth`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.DZ

open KPZDirectedLandscape.Brownian

/-- **Two-sided linear-boundary bound for drifted Brownian motion.** -/
theorem tailStep_brownian_tail (m : ℝ) {ε Λ : ℝ} (hε : 0 < ε) (hΛ : 0 < Λ) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)) {f | ∃ x, ε * |x| + Λ < |f x - f 0 - m * x|} ≤
      ENNReal.ofReal (4 * Real.exp (-(ε * Λ))) := by
  set W := brownianLaw 2 m
  have hW := is_two_sided_brownian_brownianLaw 2 m
  set V := W.map (addDrift (-m))
  have hV : isTwoSidedWiener₂ V := by
    change isTwoSidedBrownian 2 0 V
    simpa only [add_neg_cancel] using is_two_sided_brownian_map_addDrift hW (-m)
  let T : C(ℝ, ℝ) → C(ℝ, ℝ) := fun g => g.comp ⟨Neg.neg, continuous_neg⟩
  have hT : HasLaw T (V : Measure C(ℝ, ℝ)) (V : Measure C(ℝ, ℝ)) :=
    hasLaw_time_reverse hV (by simpa only [neg_zero] using (show isTwoSidedBrownian 2 0 V from
      hV))
  have hTm : Measurable T :=
    ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (-t)
  have hD := measurable_addDrift (-m)
  set U : Set C(ℝ, ℝ) := {g | ∃ t : ℝ, 0 ≤ t ∧ Λ + ε * t ≤ |g (0 + t) - g 0|}
  have hU : (V : Measure C(ℝ, ℝ)) U ≤ ENNReal.ofReal (2 * Real.exp (-(ε * Λ))) :=
    measure_crosses_linear_boundary_le hV 0 hε hΛ
  have hsub : {f : C(ℝ, ℝ) | ∃ x, ε * |x| + Λ < |f x - f 0 - m * x|} ⊆
      addDrift (-m) ⁻¹' U ∪ (T ∘ addDrift (-m)) ⁻¹' U := by
    rintro f ⟨x, hx⟩
    rcases le_or_gt 0 x with h0 | h0
    · left
      refine ⟨x, h0, ?_⟩
      have e : addDrift (-m) f (0 + x) - addDrift (-m) f 0 = f x - f 0 - m * x := by
        simp only [addDrift, ContinuousMap.coe_mk, zero_add, mul_zero, add_zero]; ring
      rw [e, abs_of_nonneg h0] at *
      linarith
    · right
      refine ⟨-x, by linarith, ?_⟩
      have e : (T (addDrift (-m) f)) (0 + -x) - (T (addDrift (-m) f)) 0 = f x - f 0 - m * x := by
        simp only [T, addDrift, ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add, neg_neg,
          neg_zero, mul_zero, add_zero]
        ring
      change Λ + ε * -x ≤ |(T (addDrift (-m) f)) (0 + -x) - (T (addDrift (-m) f)) 0|
      rw [e]
      rw [abs_of_neg h0] at hx
      linarith
  have h1 : (W : Measure C(ℝ, ℝ)) (addDrift (-m) ⁻¹' U) ≤
      ENNReal.ofReal (2 * Real.exp (-(ε * Λ))) := by
    refine (Measure.le_map_apply hD.aemeasurable U).trans ?_
    rw [← ProbabilityMeasure.toMeasure_map]
    exact hU
  have h2 : (W : Measure C(ℝ, ℝ)) ((T ∘ addDrift (-m)) ⁻¹' U) ≤
      ENNReal.ofReal (2 * Real.exp (-(ε * Λ))) := by
    refine (Measure.le_map_apply (hTm.comp hD).aemeasurable U).trans ?_
    rw [← Measure.map_map hTm hD, ← ProbabilityMeasure.toMeasure_map, hT.map_eq]
    exact hU
  calc _ ≤ (W : Measure C(ℝ, ℝ)) (addDrift (-m) ⁻¹' U ∪ (T ∘ addDrift (-m)) ⁻¹' U) :=
        measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(ε * Λ))) + ENNReal.ofReal (2 * Real.exp (-(ε * Λ))) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (4 * Real.exp (-(ε * Λ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- The bound for the independent family `B_j` with slopes `a j`. -/
theorem tailStep_brownianFamily_tail {k : ℕ} (a : Fin k → ℝ) {ε Λ : ℝ} (hε : 0 < ε)
    (hΛ : 0 < Λ) :
    brownianFamilyLaw a {B | ∃ j, ∃ x, ε * |x| + Λ < |B j x - B j 0 - a j * x|} ≤
      ENNReal.ofReal (4 * k * Real.exp (-(ε * Λ))) := by
  have hj : ∀ j, brownianFamilyLaw a
      (Function.eval j ⁻¹' {f | ∃ x, ε * |x| + Λ < |f x - f 0 - a j * x|}) ≤
        ENNReal.ofReal (4 * Real.exp (-(ε * Λ))) := by
    intro j
    have hmp := measurePreserving_eval (fun i => (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))) j
    refine (Measure.le_map_apply (measurable_pi_apply j).aemeasurable _).trans ?_
    unfold brownianFamilyLaw
    rw [hmp.map_eq]
    exact tailStep_brownian_tail (a j) hε hΛ
  have hset : {B : Fin k → C(ℝ, ℝ) | ∃ j, ∃ x, ε * |x| + Λ < |B j x - B j 0 - a j * x|} =
      ⋃ j, Function.eval j ⁻¹' {f | ∃ x, ε * |x| + Λ < |f x - f 0 - a j * x|} := by
    ext B; simp
  rw [hset]
  calc _ ≤ ∑ j, brownianFamilyLaw a
        (Function.eval j ⁻¹' {f | ∃ x, ε * |x| + Λ < |f x - f 0 - a j * x|}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin k, ENNReal.ofReal (4 * Real.exp (-(ε * Λ))) := Finset.sum_le_sum fun j _ => hj j
    _ = ENNReal.ofReal (4 * k * Real.exp (-(ε * Λ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- A uniform gap between strictly increasing slopes. -/
theorem tailStep_exists_gap {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∃ δ > 0, ∀ i j : Fin k, i < j → a i + δ ≤ a j := by
  classical
  let S : Finset ℝ := ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 < p.2).image
    fun p => a p.2 - a p.1
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, fun i j hij => ?_⟩
    · obtain ⟨p, hp, hpS⟩ := Finset.mem_image.mp (S.min'_mem hS)
      rw [← hpS]
      have := (Finset.mem_filter.mp hp).2
      linarith [ha this]
    · have : a j - a i ∈ S := Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩
      linarith [S.min'_le _ this]
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    exact absurd ⟨_, Finset.mem_image.mpr ⟨(i, j), by simp [hij], rfl⟩⟩ hS

/-- The bad event of the horizon: a nonzero value at `0`, or growth beyond `α|x| + Λ`. -/
@[expose] def tailStepHorizonBad {k : ℕ} (α Λ : ℝ) : Set (Fin k → C(ℝ, ℝ)) :=
  {R | ∃ i, R i 0 ≠ 0 ∨ ∃ x, α * |x| + Λ < R i x}

theorem measurableSet_tailStepHorizonBad {k : ℕ} (α Λ : ℝ) :
    MeasurableSet (tailStepHorizonBad (k := k) α Λ) := by
  have e : tailStepHorizonBad (k := k) α Λ = ⋃ i, ({R | R i 0 ≠ 0} ∪
      ⋃ q : ℚ, {R : Fin k → C(ℝ, ℝ) | α * |(q : ℝ)| + Λ < R i q}) := by
    ext R
    simp only [tailStepHorizonBad, mem_ofPred_eq, mem_iUnion, mem_union]
    refine exists_congr fun i => or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨q, hq⟩ => ⟨q, hq⟩⟩
    have hU : IsOpen {x : ℝ | α * |x| + Λ < R i x} :=
      isOpen_lt ((continuous_const.mul continuous_abs).add continuous_const) (R i).continuous
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨x, hx⟩
    exact ⟨q, hq⟩
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact (measurableSet_singleton (0 : ℝ)).compl.preimage
      ((continuous_eval_const (0 : ℝ)).measurable.comp (measurable_pi_apply i))
  · exact measurableSet_lt measurable_const
      ((continuous_eval_const (q : ℝ)).measurable.comp (measurable_pi_apply i))

/-- **Linear growth of the stationary horizon.** -/
theorem tailStep_horizon_tail {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∃ α C c : ℝ, 0 ≤ α ∧ 0 < c ∧ ∀ Λ : ℝ, 0 < Λ →
      horizonLaw a (tailStepHorizonBad α Λ) ≤ ENNReal.ofReal (C * Real.exp (-(c * Λ))) := by
  obtain ⟨δ, hδ, hgap⟩ := tailStep_exists_gap ha
  set Ek := tailStepLppMult k
  have hEk := tailStepLppMult_pos k
  set ε := δ / Ek
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hεE : ε * Ek = δ := div_mul_cancel₀ δ (by linarith)
  set A := ∑ j, |a j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨A + δ, 4 * k, ε / Ek, by linarith, div_pos hε (by linarith), fun Λ hΛ => ?_⟩
  set Λ₀ := Λ / Ek
  have hΛ₀ : 0 < Λ₀ := div_pos hΛ (by linarith)
  have hsub : horizon ⁻¹' tailStepHorizonBad (k := k) (A + δ) Λ ⊆
      {B | ∃ j, ∃ x, ε * |x| + Λ₀ < |B j x - B j 0 - a j * x|} := by
    intro B hB
    by_contra hgood
    simp only [mem_ofPred_eq, not_exists, not_lt] at hgood
    obtain ⟨i, hi⟩ := hB
    rcases hi with h0 | ⟨x, hx⟩
    · exact h0 (by simp [horizon_apply])
    · let c : ℕ → ℝ := fun j => if h : j < k then a ⟨j, h⟩ else 0
      have hgrow := tailStep_lpp_growth (i : ℕ) (natExtend B) c ε Λ₀ hε.le hΛ₀.le
        (fun j hj y => by
          have hjk : j < k := lt_of_le_of_lt hj i.isLt
          simpa [natExtend, c, hjk] using hgood ⟨j, hjk⟩ y)
        (fun i' j' hij hj => by
          have hjk : j' < k := lt_of_le_of_lt hj i.isLt
          have hik : i' < k := hij.trans hjk
          simp only [c, hjk, hik, ↓reduceDIte]
          have h1 := hgap ⟨i', hik⟩ ⟨j', hjk⟩ (Fin.mk_lt_mk.mpr hij)
          have h2 : tailStepLppMult i * ε ≤ Ek * ε :=
            mul_le_mul_of_nonneg_right (tailStepLppMult_mono (Nat.le_of_lt i.isLt)) hε.le
          linarith) x
      have hci : c i = a i := by simp [c, i.isLt]
      rw [hci, ← horizon_apply] at hgrow
      have hEi : tailStepLppMult i ≤ Ek := tailStepLppMult_mono (Nat.le_of_lt i.isLt)
      have hai : |a i| ≤ A :=
        Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h1 := (abs_le.mp hgrow).2
      have h2 : tailStepLppMult i * (ε * |x| + Λ₀) ≤ Ek * (ε * |x| + Λ₀) :=
        mul_le_mul_of_nonneg_right hEi (by positivity)
      have h3 : Ek * (ε * |x| + Λ₀) = δ * |x| + Λ := by
        simp only [Λ₀]; rw [mul_add, ← mul_assoc, mul_comm Ek ε, hεE, mul_div_cancel₀ _ (by
          linarith)]
      have h4 : a i * x ≤ A * |x| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      linarith
  unfold horizonLaw
  rw [Measure.map_apply (measurable_horizon k) (measurableSet_tailStepHorizonBad _ _)]
  refine (measure_mono hsub).trans ((tailStep_brownianFamily_tail a hε hΛ₀).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have : ε * Λ₀ = ε / Ek * Λ := by simp only [Λ₀]; ring
  rw [this]

end KPZIdentification.DZ

end
