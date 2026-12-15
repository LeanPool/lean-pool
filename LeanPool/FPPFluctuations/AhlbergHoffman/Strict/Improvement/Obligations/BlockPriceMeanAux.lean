/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySaving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutoffComparisonMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTailAuxBasic

/-!
# Helpers for `blockPrice_mean`: the assembly

Source: Part V, Section 9.4. `blockPrice_mean_main` is the statement of `blockPrice_mean`, proved by
choosing the
constants in the paper's order and averaging `cutoffComparison_mean` over the dyadic cutoffs `M_h =
2^h T`,
`0 ≤ h < J`: `J⁻¹ ∑_h w_{M_h} = w` gives `primarySaving` for the first term, and
`geometricCutoffSum`
with `crossingCost_abs_mean` bounds the third.

Order of the constants. `δ₀` is the least of the neighborhoods of the four dependencies; `C₁`, `s₀`
are those
of `primarySaving`, `L₀` is the larger of the thresholds of `cutoffComparison_mean` and
`blockPrice_integrable`. After `L` and
`q_s`: `Q₀, T₀` of `primarySaving`, `C₁b = C_b / b` with `C_b` of `cutoffComparison_mean`, and
`C₂b = (1 + c) (2 C₀ c) / b` with `c = b + a₁` and `C₀` of `crossingCost_abs_mean`. Then, for `Q ≥
Q₀`, `ζ`, the threshold `T_min` is
the larger of those of `primarySaving` and `cutoffComparison_mean`; the tolerance is the least of
those and `δ₀`; the scale
`(N, q)` collects those of the four dependencies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockPriceMeanAux

/-- The number of indices of the enlarged range `[m b, (m + 1) b + a₁)` is `b + a₁`. -/
theorem card_Ico_cast (L : ℕ) (m : ℤ) :
    ((Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L)).card : ℝ) =
      (blockLength L : ℝ) + (blockShift L : ℝ) := by
  rw [Int.card_Ico]
  have hz : 0 ≤ blockLength L + blockShift L := by unfold blockLength blockShift; positivity
  have h : (m + 1) * blockLength L + blockShift L - m * blockLength L =
      blockLength L + blockShift L := by ring
  rw [h]
  have hi := Int.toNat_of_nonneg hz
  have : (((blockLength L + blockShift L).toNat : ℤ) : ℝ) = ((blockLength L + blockShift L : ℤ) :
    ℝ) := by
    rw [hi]
  push_cast at this
  exact_mod_cast this

/-- The statement of `blockPrice_mean`. -/
theorem blockPrice_mean_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∃ C₁ s₀ : ℝ, 0 ≤ C₁ ∧ 0 < s₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₀ → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ Q₀ T₀ C₁b C₂b : ℝ, 1 ≤ Q₀ ∧ 1 ≤ T₀ ∧ 0 ≤ C₁b ∧ 0 ≤ C₂b ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ζ : ℝ, 0 < ζ →
        ζ ≤ 1 →
        ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, max T_min T₀ ≤ T → ∀ J : ℕ, 1 ≤ J →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
            NearFaceEndpoints δ g →
            ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
              ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤
                B n →
                ∀ m : ℤ,
                  letI := worldMeasurableSpace π.U BlockLabel
                  (∀ a : ℕ, a < q_s →
                    Integrable (blockPrice π L ((a : ℝ) * rowSpacing g) m) (worldLaw P π.U
                      BlockLabel)) ∧
                  ((blockLength L : ℝ)⁻¹ * ((1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                      ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) m x ∂(worldLaw P π.U
                        BlockLabel)) ≤
                    C₁ * (g.s : ℝ) + ζ + C₁b / T + C₂b * (1 + Q) / (J : ℝ) - 4 / π.value) := by
  classical
  obtain ⟨δ₁, hδ₁, C₁, s₀, hC₁, hs₀, hprim⟩ := primarySaving P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hcut⟩ := cutoffComparison_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, habs⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₄, hδ₄, L₄, _, hint⟩ := blockPrice_integrable P F hPF p hp hMoment hAtom μ hμ f
  let δ₀ := min δ₁ (min δ₂ (min δ₃ δ₄))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))
  refine ⟨δ₀, hδ₀, max L₂ L₄, hL₂.trans (le_max_left _ _), C₁, s₀, hC₁, hs₀, ?_⟩
  intro L hL q_s hq1 hqs0 hqs1
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans hL
  have hL4 : L₄ ≤ L := (le_max_right _ _).trans hL
  have hqpos : 0 < q_s := by
    rcases Nat.eq_zero_or_pos q_s with h | h
    · subst h; simp at hq1
    · exact h
  obtain ⟨Q₀, T₀, hQ₀, hT₀, hprim'⟩ := hprim q_s hq1 hqs0 hqs1
  obtain ⟨C_b, hCb, Tmin2, hTmin2, hcut'⟩ := hcut L hL2 q_s hq1 hqs1
  obtain ⟨C₀, hC₀, habs'⟩ := habs q_s hq1 hqs1
  have hb : (0 : ℝ) < (blockLength L : ℝ) := by
    unfold blockLength
    have : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL₂.trans hL2
    push_cast
    linarith
  have hc : (0 : ℝ) ≤ (blockLength L : ℝ) + (blockShift L : ℝ) := by
    unfold blockLength blockShift
    positivity
  refine ⟨Q₀, T₀, C_b / (blockLength L : ℝ),
    (1 + ((blockLength L : ℝ) + (blockShift L : ℝ))) *
      (2 * C₀ * ((blockLength L : ℝ) + (blockShift L : ℝ))) / (blockLength L : ℝ),
    hQ₀, hT₀, div_nonneg hCb hb.le, by positivity, ?_⟩
  intro Q hQ ζ hζ0 hζ1
  obtain ⟨Tmin1, hTmin1, hprim''⟩ := hprim' Q hQ ζ hζ0 hζ1
  refine ⟨max Tmin1 Tmin2, lt_max_of_lt_left hTmin1, ?_⟩
  intro T hT J hJ
  have hT1 : max Tmin1 T₀ ≤ T :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hT)) ((le_max_right _ _).trans hT)
  have hT2 : Tmin2 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := hTmin2.trans_le hT2
  have hQ0 : 0 ≤ Q := (zero_le_one.trans hQ₀).trans hQ
  obtain ⟨δa, hδa, hδa₀, hprim'''⟩ := hprim'' T hT1 J hJ
  obtain ⟨δb, hδb, hδb₀, hcut''⟩ := hcut' T hT2
  refine ⟨min (min δa δb) δ₀, lt_min (lt_min hδa hδb) hδ₀, min_le_right _ _, ?_⟩
  intro g hg hnear B hB
  have hn₁ : NearFaceEndpoints δa g := hnear.mono ((min_le_left _ _).trans (min_le_left _ _))
  have hn₂ : NearFaceEndpoints δb g := hnear.mono ((min_le_left _ _).trans (min_le_right _ _))
  have hn₃ : NearFaceEndpoints δ₃ g := hnear.mono
    ((min_le_right _ _).trans ((min_le_right δ₁ _).trans ((min_le_right δ₂ _).trans (min_le_left δ₃
      δ₄))))
  have hn₄ : NearFaceEndpoints δ₄ g := hnear.mono
    ((min_le_right _ _).trans ((min_le_right δ₁ _).trans ((min_le_right δ₂ _).trans (min_le_right
      δ₃ δ₄))))
  obtain ⟨N₁, q₁, h₁⟩ := hprim''' g hg hn₁ B hB
  obtain ⟨N₂, q₂, h₂⟩ := hcut'' g hg hn₂ B hB
  obtain ⟨N₃, q₃, h₃⟩ := habs' g hg hn₃
  obtain ⟨N₄, q₄, h₄⟩ := hint L hL4 q_s hq1 g hg (by rw [hg]; exact hqs1) hn₄
  refine ⟨max (max N₁ N₂) (max N₃ N₄), q₁ * q₂ * q₃ * q₄, ?_⟩
  intro n hn hqn π hπ m
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : N₄ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hqn' : (q₁ : ℕ) * q₂ * q₃ * q₄ ∣ (n : ℕ) := hqn
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hqn'
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _).trans hqn'
  have hq₃ : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hqn'
  have hq₄ : (q₄ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  let := worldMeasurableSpace π.U BlockLabel
  have hprob : IsProbabilityMeasure (worldLaw P π.U BlockLabel) :=
    EndTailAux.isProbabilityMeasure_worldLaw P π.U BlockLabel
  refine ⟨fun a ha => (h₄ n hn4 hq₄ π a ha m).2, ?_⟩
  -- the measurability, integrability and mean bound of the crossing costs
  have hZm : ∀ a, a < q_s → ∀ i, Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) i) :=
    fun a ha i => (h₃ n hn3 hq₃ π L a ha i).1
  have hZi : ∀ a, a < q_s → ∀ i, Integrable (crossingCost π L ((a : ℝ) * rowSpacing g) i)
      (worldLaw P π.U BlockLabel) := fun a ha i =>
    BlockPriceIntegrableAux.integrable_of_abs_mean (hZm a ha i) (h₃ n hn3 hq₃ π L a ha i).2
  have hZabs : ∀ a, a < q_s → ∀ i, ∫ x, |crossingCost π L ((a : ℝ) * rowSpacing g) i x|
      ∂(worldLaw P π.U BlockLabel) ≤ C₀ := fun a ha i =>
    integral_abs_le _ (hZm a ha i) hC₀ (h₃ n hn3 hq₃ π L a ha i).2
  -- the per-cutoff inequalities
  have hcomp := fun k (_ : k ∈ Finset.range J) =>
    h₂ n hn2 hq₂ π hπ m Q (2 ^ k * T) hQ0 (le_mul_of_one_le_left hTpos.le (one_le_pow₀ (by
      norm_num)))
  -- the capped mean
  have hX := (h₁ n hn1 hq₁ π hπ L 0).2
  have hXeq : (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
      ∫ x, capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g) 0 x)
        ∂(worldLaw P π.U BlockLabel) =
      (J : ℝ)⁻¹ * ∑ k ∈ Finset.range J, ((1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
        ∫ x, capClip Q (2 ^ k * T) (crossingCost π L ((a : ℝ) * rowSpacing g) 0 x)
          ∂(worldLaw P π.U BlockLabel)) := by
    rw [Finset.sum_congr rfl fun a ha => integral_capWeight (worldLaw P π.U BlockLabel)
      (hZm a (Finset.mem_range.mp ha) 0) hQ0 hTpos.le J]
    exact avg_swap q_s J _
  -- the tail terms
  have hS := sum_tail_le (q := q_s) (J := J) hqpos
    (Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L))
    (fun k => 2 ^ k * T)
    (fun a i k => (worldLaw P π.U BlockLabel
      {x | 2 ^ k * T < crossingCost π L ((a : ℝ) * rowSpacing g) i x}).toReal) (C := 2 * C₀)
    (fun a ha i _ =>
      (cutoff_prob_sum (worldLaw P π.U BlockLabel) (hZm a (Finset.mem_range.mp ha) i)
        (hZi a (Finset.mem_range.mp ha) i) hTpos J).trans
        (mul_le_mul_of_nonneg_left (hZabs a (Finset.mem_range.mp ha) i) (by norm_num)))
  rw [card_Ico_cast] at hS
  have hAvg := average_cutoffs (J := J) hJ
    (Avg := (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
      ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) m x ∂(worldLaw P π.U BlockLabel))
    (b := (blockLength L : ℝ)) (Cb := C_b / T)
    (K := 1 + ((blockLength L : ℝ) + (blockShift L : ℝ)) * Q)
    (A := fun k => (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
      ∫ x, capClip Q (2 ^ k * T) (crossingCost π L ((a : ℝ) * rowSpacing g) 0 x)
        ∂(worldLaw P π.U BlockLabel))
    (S := fun k => (2 ^ k * T) *
      ∑ i ∈ Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L),
        ((1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s, (worldLaw P π.U BlockLabel
          {x | 2 ^ k * T < crossingCost π L ((a : ℝ) * rowSpacing g) i x}).toReal))
    (fun k hk => by simpa only [mul_assoc] using hcomp k hk)
  have := assemble (b := (blockLength L : ℝ)) hb hTpos (by exact_mod_cast hJ) hQ0 hc hC₀ rfl
    ((le_of_eq hXeq.symm).trans hX) hAvg hS
  linarith only [this]

end AhlbergHoffman.Strict.Improvement.BlockPriceMeanAux
