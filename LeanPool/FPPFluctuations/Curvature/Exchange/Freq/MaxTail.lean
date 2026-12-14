/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Arrangements
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform stretched exponential tail for the normalized shell maximum. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem cxFreq_union_tail_by_dist {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (U : ℕ → Set Ω) (R : Finset ℕ) (a : ℕ) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (hU : ∀ j ∈ R, Q (U j) ≤ ENNReal.ofReal (g (j - a + (a - j)))) :
    ∃ E : ℕ → Set Ω, (⋃ j ∈ R, U j) ⊆ ⋃ d, E d ∧
      ∀ d, Q (E d) ≤ ENNReal.ofReal (2 * g d) := by
  classical
  let V (j : ℕ) := if j ∈ R then U j else ∅
  let E (d : ℕ) := V (a + d) ∪ (if d ≤ a then V (a - d) else ∅)
  refine ⟨E, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hj, hx⟩ := Set.mem_iUnion.mp hx
    rcases le_total a j with h | h
    · refine Set.mem_iUnion.mpr ⟨j - a, Or.inl ?_⟩
      simpa only [V, Nat.add_sub_of_le h, ite_eq_left hj] using hx
    · refine Set.mem_iUnion.mpr ⟨a - j, Or.inr ?_⟩
      simpa only [V, Nat.sub_le, ite_true, Nat.sub_sub_self h, ite_eq_left hj] using hx
  · intro d
    have hV (j : ℕ) : Q (V j) ≤ ENNReal.ofReal (g (j - a + (a - j))) := by
      by_cases hj : j ∈ R
      · simpa only [V, ite_eq_left hj] using hU j hj
      · simp [V, hj]
    have h₁ : Q (V (a + d)) ≤ ENNReal.ofReal (g d) := by
      have hh : a + d - a + (a - (a + d)) = d := by omega
      simpa only [hh] using hV (a + d)
    have h₂ : Q (if d ≤ a then V (a - d) else ∅) ≤ ENNReal.ofReal (g d) := by
      split
      · rename_i h
        have hh : a - d - a + (a - (a - d)) = d := by omega
        simpa only [hh] using hV (a - d)
      · simp
    refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← ENNReal.ofReal_add (hg d) (hg d), two_mul]

/-- Recover an unweighted value from its entry in a weighted maximum. -/
theorem cxFreq_weighted_exceed {w : ℝ≥0∞} {x s α : ℝ} (hx : 0 < x) (hs : 0 ≤ s)
    (h : ENNReal.ofReal s < w * ENNReal.ofReal (x ^ (-α))) :
    ENNReal.ofReal (s * x ^ α) < w := by
  by_contra! hle
  have hh : w * ENNReal.ofReal (x ^ (-α)) ≤
      ENNReal.ofReal (s * x ^ α) * ENNReal.ofReal (x ^ (-α)) := by gcongr
  rw [← ENNReal.ofReal_mul (mul_nonneg hs (Real.rpow_nonneg hx.le _)),
    mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one] at hh
  exact h.not_ge hh

/-- The probability of a large normalized maximum. The polynomial bound on the number of entries
also accommodates the modified fields on the central layer. -/
theorem cxFreq_max_tail_constants {c κ α : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hα : 0 < α) (b : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (μ : PtNorm 1) (t : ℝ) (k : ℕ) (c₁ uStar ε Cε D : ℝ) (o ō : Site)
      (R : Finset ℕ) (a : ℕ) (I : ℤ × ℤ) (M C : ℝ), 0 ≤ M → 0 ≤ C →
      (∀ j ∈ R, ((cxFreqEntries (respShift μ k t) k a j R o ō I).card : ℝ) ≤
        M * ((2 : ℝ) ^ (j - a + (a - j))) ^ b) →
      (∀ p : Finset ℕ × Bool × Option ℤ, ∀ s : ℝ, 0 ≤ s →
        pairLaw F {z | ENNReal.ofReal s < cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z} ≤
          ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) →
      ∀ s : ℝ, 0 ≤ s → pairLaw F {z | ENNReal.ofReal s <
        cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α z} ≤
        ENNReal.ofReal ((B * M * C + Real.exp (c / 2)) * Real.exp (-(c / 2) * s ^ κ)) := by
  obtain ⟨B, hB, hdyadic⟩ := cxFreq_dyadic_union_tail hc hκ hα b
  refine ⟨2 * B, by positivity, ?_⟩
  intro F _ μ t k c₁ uStar ε Cε D o ō R a I M C hM hC hcard htail s hs
  by_cases hs₁ : 1 ≤ s
  · let U (j : ℕ) :=
      ⋃ p ∈ cxFreqEntries (respShift μ k t) k a j R o ō I,
        {z | ENNReal.ofReal (s * ((2 : ℝ) ^ (j - a + (a - j))) ^ α) <
          cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z}
    let g (d : ℕ) := (M * C) * ((2 : ℝ) ^ d) ^ b *
      Real.exp (-c * (s * ((2 : ℝ) ^ d) ^ α) ^ κ)
    have hU (j : ℕ) (hj : j ∈ R) :
        pairLaw F (U j) ≤ ENNReal.ofReal (g (j - a + (a - j))) := by
      let S := cxFreqEntries (respShift μ k t) k a j R o ō I
      let x := s * ((2 : ℝ) ^ (j - a + (a - j))) ^ α
      refine (measure_biUnion_finset_le S _).trans ?_
      calc
        _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C * Real.exp (-c * x ^ κ)) :=
          Finset.sum_le_sum fun p _ => htail p x (by positivity)
        _ = ENNReal.ofReal ((S.card : ℝ) * (C * Real.exp (-c * x ^ κ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ (M * ((2 : ℝ) ^ (j - a + (a - j))) ^ b) * (C * Real.exp (-c * x ^ κ)) :=
              mul_le_mul_of_nonneg_right (hcard j hj) (by positivity)
            _ = _ := by dsimp [g, x]; ring
    obtain ⟨E, hcov, hE⟩ := cxFreq_union_tail_by_dist (pairLaw F) U R a g
      (fun d => by dsimp [g]; positivity) hU
    have hsub : {z | ENNReal.ofReal s < cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α z} ⊆
        ⋃ j ∈ R, U j := by
      intro z hz
      change ENNReal.ofReal s < _ at hz
      rw [cxFreqMax, Finset.lt_sup_iff] at hz
      obtain ⟨j, hj, hz⟩ := hz
      rw [Finset.lt_sup_iff] at hz
      obtain ⟨p, hp, hz⟩ := hz
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,
        Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,
          cxFreq_weighted_exceed (by positivity) hs hz⟩⟩⟩⟩
    have hbound (d : ℕ) : (pairLaw F) (E d) ≤
        ENNReal.ofReal (2 * (M * C) * (2 ^ d) ^ b * Real.exp (-c * (s * (2 ^ d) ^ α) ^ κ)) := by
      exact (hE d).trans_eq (congrArg ENNReal.ofReal (by dsimp only [g]; ring))
    refine (measure_mono (hsub.trans hcov)).trans
      ((hdyadic (pairLaw F) E (2 * (M * C)) s (by positivity) hs₁ hbound).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hh := Real.exp_nonneg (c / 2)
    nlinarith only [mul_nonneg hh (Real.exp_nonneg (-(c / 2) * s ^ κ))]
  · have hsmall : s ^ κ ≤ 1 := Real.rpow_le_one hs (le_of_not_ge hs₁) hκ.le
    have hexp : Real.exp (-(c / 2)) ≤ Real.exp (-(c / 2) * s ^ κ) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsmall (half_pos hc).le])
    have hmain : 1 ≤ (2 * B * M * C + Real.exp (c / 2)) * Real.exp (-(c / 2) * s ^ κ) := by
      calc
        _ = Real.exp (c / 2) * Real.exp (-(c / 2)) := by rw [← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg
        _)
    have : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
    calc
      _ ≤ pairLaw F Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmain

/-- A stretched exponential bound forces the maximum to be finite almost surely. -/
theorem cxFreq_ae_ne_top {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (W : Ω → ℝ≥0∞)
    {C c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (h : ∀ s : ℝ, 0 ≤ s → Q {z | ENNReal.ofReal s < W z} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^
    κ))) :
    ∀ᵐ z ∂Q, W z ≠ ⊤ := by
  simp only [ae_iff, not_ne_iff]
  have hdecay : Tendsto (fun s : ℝ => C * Real.exp (-c * s ^ κ)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_rpow_atTop hκ).const_mul_atTop_of_neg
    (neg_neg_of_pos hc))
    simpa only [mul_zero, Function.comp_apply] using hh.const_mul C
  have hlim := ENNReal.tendsto_ofReal hdecay
  rw [ENNReal.ofReal_zero] at hlim
  apply le_antisymm _ bot_le
  exact ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    refine (measure_mono (s := {z | W z = ⊤}) (fun z hz => ?_)).trans (h s hs)
    change ENNReal.ofReal s < W z
    rw [hz]
    exact ENNReal.ofReal_lt_top)

end FPPCurvature
