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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutoffComparisonMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MiddleTermBound
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstSumMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean

/-!
# The comparison in mean at one cutoff (Part V, Section 9.4)

Source: Part V, Section 9.4. Part of `blockPrice_mean`: the phase-averaged mean of Part V, (9.9) at
ONE cutoff `M ≥ T`. For `L ≥ L₀`, `Q ≥ 0`, `M ≥ T ≥ T_min`:
`Ē V_m ≤ b Ē w_M(Z_0) + C_b/T + [1 + (b + a₁) Q] M ∑_{i ∈ [m b, (m+1) b + a₁)} Ē P{Z_i > M}`
(`w_M = capClip Q M`, `Ē` the phase average; the last sum is over the enlarged index range of Part
V, Section 9.4).
Proof: take expectations in the pointwise inequality of `blockComparison` (`K = b + a₁ ≥ |[t_m,
t_{m+1})|`, `U = U(t_m, t_{m+1})`, applied for every `x`; `[t_m, t_{m+1}) ⊂ [m b, (m+1) b + a₁)`):
the first sum has mean `b E w_M(Z_0)`
(`firstSum_mean`), the middle term has phase-averaged mean at most `C_b/T` (`middleTerm_bound`), the
third term is enlarged to the range `[m b, (m+1) b + a₁)` (its summands are nonnegative);
integrability of `V_m` and of the pieces: `blockPrice_integrable`, `crossingCost_abs_mean`.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.4); `C_b` after `q_s`.
About 150 lines.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The comparison inequality holds in phase-averaged mean at one cutoff (Part V, Section 9.4). -/
theorem cutoffComparison_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C_b : ℝ, 0 ≤ C_b ∧ ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, T_min ≤ T →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ g →
          ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n →
              ∀ (m : ℤ) (Q M : ℝ), 0 ≤ Q → T ≤ M →
                letI := worldMeasurableSpace π.U BlockLabel
                (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                    ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) m x ∂(worldLaw P π.U BlockLabel) ≤
                  (blockLength L : ℝ) * ((1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                      ∫ x, capClip Q M (crossingCost π L ((a : ℝ) * rowSpacing g) 0 x) ∂(worldLaw P
                        π.U BlockLabel)) +
                    C_b / T +
                    (1 + ((blockLength L : ℝ) + (blockShift L : ℝ)) * Q) * M *
                      ∑ i ∈ Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L),
                        (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                          (worldLaw P π.U BlockLabel {x | M < crossingCost π L ((a : ℝ) *
                            rowSpacing g) i x}).toReal := by
  classical
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hmid⟩ := middleTerm_bound P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hfirst⟩ := firstSum_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, _, hint⟩ := blockPrice_integrable P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₄, hδ₄, habs⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  let δ₀ := min δ₁ (min δ₂ (min δ₃ δ₄))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))
  refine ⟨δ₀, hδ₀, max L₁ L₃, hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL q_s hq1 hqs
  obtain ⟨C_b, hCb, T_min, hTmin, hmid'⟩ := hmid L ((le_max_left _ _).trans hL) q_s hq1 hqs
  obtain ⟨_, _, habs'⟩ := habs q_s hq1 hqs
  refine ⟨C_b, hCb, T_min, hTmin, ?_⟩
  intro T hT
  have hTpos : 0 < T := hTmin.trans_le hT
  obtain ⟨δ, hδ, _, hmid''⟩ := hmid' T hT
  refine ⟨min δ δ₀, lt_min hδ hδ₀, min_le_right _ _, ?_⟩
  intro g hg hnear B hB
  have hn₀ : NearFaceEndpoints δ₀ g := hnear.mono (min_le_right _ _)
  have hn₁ : NearFaceEndpoints δ g := hnear.mono (min_le_left _ _)
  have hn₂ : NearFaceEndpoints δ₂ g := hn₀.mono ((min_le_right δ₁ _).trans (min_le_left δ₂ _))
  have hn₃ : NearFaceEndpoints δ₃ g := hn₀.mono
    ((min_le_right δ₁ _).trans ((min_le_right δ₂ _).trans (min_le_left δ₃ δ₄)))
  have hn₄ : NearFaceEndpoints δ₄ g := hn₀.mono
    ((min_le_right δ₁ _).trans ((min_le_right δ₂ _).trans (min_le_right δ₃ δ₄)))
  obtain ⟨N₁, q₁, h₁⟩ := hmid'' g hg hn₁ B hB
  obtain ⟨N₂, q₂, h₂⟩ := hfirst q_s hq1 hqs g hg hn₂
  obtain ⟨N₃, q₃, h₃⟩ := hint L ((le_max_right _ _).trans hL) q_s hq1 g hg
    (by rw [hg]; exact hqs) hn₃
  obtain ⟨N₄, q₄, h₄⟩ := habs' g hg hn₄
  refine ⟨max (max N₁ N₂) (max N₃ N₄), q₁ * q₂ * q₃ * q₄, ?_⟩
  intro n hn hqn π hπ m Q M hQ hM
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
  have hqpos : 0 < q_s := by
    rcases Nat.eq_zero_or_pos q_s with h | h
    · subst h; simp at hq1
    · exact h
  let := worldMeasurableSpace π.U BlockLabel
  let ν := worldLaw P π.U BlockLabel
  let φ := fun a : ℕ => (a : ℝ) * rowSpacing g
  let H := fun a x => if M < offerCost π L (φ a) m (selectedPair π L (φ a) m x) x then
    ∑ i ∈ Finset.Ico (selectedEnd π L (φ a) m x) (selectedEnd π L (φ a) (m + 1) x),
      (if M < crossingCost π L (φ a) i x then max (crossingCost π L (φ a) i x) 0 else 0)
    else 0
  have hphase := fun a (ha : a ∈ Finset.range q_s) =>
    CutoffComparisonMeanAux.phase_comparison hPF π L (φ a) m hQ (hTpos.trans_le hM)
      (fun i => (h₄ n hn4 hq₄ π L a (Finset.mem_range.mp ha) i).1)
      (fun i => BlockPriceIntegrableAux.integrable_of_abs_mean
        (h₄ n hn4 hq₄ π L a (Finset.mem_range.mp ha) i).1
        (h₄ n hn4 hq₄ π L a (Finset.mem_range.mp ha) i).2)
      (h₃ n hn3 hq₃ π a (Finset.mem_range.mp ha) m).2
  have hH : (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s, ∫ x, H a x ∂ν ≤ C_b / T := by
    apply CutoffComparisonMeanAux.average_integral_le ν hqpos H (div_nonneg hCb hTpos.le)
      (fun a ha => (hphase a ha).1)
    · intro a _ x
      dsimp only [H]
      split_ifs
      · exact Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact le_max_right _ _
          · rfl
      · rfl
    · exact h₁ n hn1 hq₁ π hπ m M hM
  apply CutoffComparisonMeanAux.average_comparison (H := fun a => ∫ x, H a x ∂ν) _ hH
  intro a ha
  have h := (hphase a ha).2
  rw [h₂ n hn2 hq₂ π L a (Finset.mem_range.mp ha) Q M hQ (hTpos.le.trans hM) m] at h
  exact h

end AhlbergHoffman.Strict.Improvement
