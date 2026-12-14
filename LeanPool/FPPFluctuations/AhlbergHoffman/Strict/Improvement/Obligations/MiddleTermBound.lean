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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EndTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependence
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MiddleTermBoundAux

/-!
# The middle term of the comparison (Part V, Section 9.4)

Source: Part V, Section 9.4 ("For the middle term, indices within `R` of either actual end
contribute at most `K_{t_m} 1{K_{t_m} > M} + K_{t_{m+1}} 1{K_{t_{m+1}} > M}`. Its mean is `O_R(1/T)`
by (block:end-tail).
For the other indices sum over the four deterministic cut pairs and drop the event of selecting a
given pair. At a fixed phase apply (block:independence) to its whole interior sum. Thus `Ē[1{U(t,u')
> M} ∑_{I°} Z_i⁺] ≤ (b + a₁) C₀
Ē P{U(t,u') > T} ≤ C'_b/T`. Adding the four bounds and the end terms costs `O_b(1/T)`, uniformly in
the input class."). Part of `blockPrice_mean`.
For `L ≥ L₀`, the phase cycle with `s < 1/10`, then `C_b` (after `q_s`), `T_min`, every `T ≥ T_min`,
the direction tolerance `δ ≤ δ₀`, every geometry within `δ` and every `B` with `B n / n → 0`, every
pair with `β ≤ B n`, every
block `m` and every cutoff `M ≥ T`: the phase-averaged mean of `1{U(t_m, t_{m+1}) > M} ∑_{i ∈ [t_m,
t_{m+1})} Z_i⁺ 1{Z_i > M}` (`U` the alternative cost of the SELECTED pair, `t_m, t_{m+1}` the
selected ends) is at most
`C_b / T` (lower integral in `ℝ≥0∞`, so no integrability is needed).
Proof: split `[t_m, t_{m+1})` into the indices within `R` of an end (at most `K_{t_m} 1{K_{t_m} >
M}` and the same at `t_{m+1}`, `endTail`, `M ≥ T`) and `I°(t, u')` for the selected pair; over the
four deterministic pairs
(the indicator of selecting a pair is dropped); at each phase, `offerIndependence` makes `1{U > M}`
independent of `∑_{I°} Z_i⁺ 1{Z_i > M} ≤ ∑_{I°} Z_i⁺`, whose mean is at most `(b + a₁) C₀`
(`crossingCost_abs_mean`);
`PBar(U > M) ≤ PBar(U > T) ≤ C_b'/T` by `offerTail`. The constant is the sum of the end terms and
the
interior term.
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.4); `C_b` after `q_s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The phase-averaged middle term of the comparison is at most `C_b/T` (Part V, Section 9.4). -/
theorem middleTerm_bound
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
              ∀ (m : ℤ) (M : ℝ), T ≤ M →
                letI := worldMeasurableSpace π.U BlockLabel
                (q_s : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q_s,
                    ∫⁻ x, ENNReal.ofReal
                      (if M < offerCost π L ((a : ℝ) * rowSpacing g) m (selectedPair π L ((a : ℝ) *
                        rowSpacing g) m x) x then
                        ∑ i ∈ Finset.Ico (selectedEnd π L ((a : ℝ) * rowSpacing g) m x)
                          (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x),
                          (if M < crossingCost π L ((a : ℝ) * rowSpacing g) i x then max
                            (crossingCost π L ((a : ℝ) * rowSpacing g) i x) 0 else 0)
                      else 0) ∂(worldLaw P π.U BlockLabel) ≤
                  ENNReal.ofReal (C_b / T) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hEnd⟩ := endTail P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hInd⟩ := offerIndependence P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, hL₃, hOff⟩ := offerTail P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₄, hδ₄, hAbs⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    max (max L₁ L₂) L₃, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L hL q_s hq1 hq8
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLc : L₃ ≤ L := (le_max_right _ _).trans hL
  have hq0 : 0 < q_s := by
    rcases Nat.eq_zero_or_pos q_s with h | h
    · subst h; simp at hq1
    · exact h
  obtain ⟨C_e, hCe, hEnd'⟩ := hEnd L hLa q_s hq1 hq8
  obtain ⟨C_a, hCa, hAbs'⟩ := hAbs q_s hq1 hq8
  obtain ⟨C_o, hCo, T_min, hTmin, hOff'⟩ := hOff L hLc q_s hq1 hq8
  refine ⟨4 * ((2 * (blockR L : ℝ) + 1) * C_e) ^ 2 + 144 * (L : ℝ) * C_a * C_o, ?_, T_min, hTmin,
    ?_⟩
  · have : 0 ≤ 2 * (blockR L : ℝ) + 1 := by unfold blockR; positivity
    positivity
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le hTmin hT
  obtain ⟨δ, hδ, hδ₀, hOff''⟩ := hOff' T hT
  refine ⟨min δ (min (min δ₁ δ₂) δ₄), lt_min hδ (lt_min (lt_min hδ₁ hδ₂) hδ₄), ?_, ?_⟩
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans hδ₀
    · exact (min_le_right _ _).trans (min_le_right _ _)
  intro g hg hnear B hB
  have hn₁ : NearFaceEndpoints δ₁ g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hn₂ : NearFaceEndpoints δ₂ g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hn₃ : NearFaceEndpoints δ g := hnear.mono (min_le_left _ _)
  have hn₄ : NearFaceEndpoints δ₄ g := hnear.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₁, q₁, h₁⟩ := hEnd' g hg hn₁
  obtain ⟨N₂, q₂, h₂⟩ := hInd L hLb q_s hq1 g hg (by rw [hg]; exact hq8) hn₂
  obtain ⟨N₃, q₃, h₃⟩ := hOff'' g hg hn₃ B hB
  obtain ⟨N₄, q₄, h₄⟩ := hAbs' g hg hn₄
  refine ⟨max (max N₁ N₂) (max N₃ N₄), q₁ * q₂ * q₃ * q₄, ?_⟩
  intro n hn hqn π hπ m M hM
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : N₄ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hqn' : (q₁ : ℕ) * q₂ * q₃ * q₄ ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (q₁ : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hqn'
  have hqn2 : (q₂ : ℕ) ∣ (n : ℕ) :=
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _).trans hqn'
  have hqn3 : (q₃ : ℕ) ∣ (n : ℕ) := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hqn'
  have hqn4 : (q₄ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  have hD : 0 ≤ ((2 * (blockR L : ℝ) + 1) * C_e) ^ 2 := sq_nonneg _
  have hMpos : 0 < M := lt_of_lt_of_le hTpos hM
  exact MiddleTermBoundAux.middle_main π (L := L) (fun a : ℕ => (a : ℝ) * rowSpacing g) m hq0 hCa
    hCo hD
    hTpos hM
    (fun a ha i => (h₄ n hn4 hqn4 π L a ha i).1)
    (fun a ha i => (h₄ n hn4 hqn4 π L a ha i).2)
    (fun a ha => (h₁ n hn1 hqn1 π a ha m).2.2 M hMpos)
    (fun a ha => (h₁ n hn1 hqn1 π a ha (m + 1)).2.2 M hMpos)
    (fun a ha c => ⟨(h₂ n hn2 hqn2 π a ha m c).1, (h₂ n hn2 hqn2 π a ha m c).2.2⟩)
    (fun c => (h₃ n hn3 hqn3 π hπ m c).2)

end AhlbergHoffman.Strict.Improvement
