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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkExcessAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ColumnWalkExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# The excess of a block walk, `Q_n(π_m) = β V_m + ψ_{m+1} - ψ_m`

Source: Part V, Section 9.5 ("It follows that `V_m` is integrable and `Q_n(π_m) = β V_m + ψ_{m+1} -
ψ_m`") with Part V, Section 9.4. For `L ≥ L₀` and a
phase `a σ`, almost surely, for every block `m`: if `blockWalk π L φ m x = some w` and the primary
nodes `c_{t_m} = (g_m, w_m)`,
`c_{t_{m+1}} = (g_{m+1}, w_{m+1})` of the selected ends exist, then the raw excess of the walk in
the PHYSICAL weights is
`Q_n(w) = β V_m + ψ_{m+1} - ψ_m` with `ψ_m = gaugeAt (wall t_m) (primary) w_m` the gauge of the wall
at the selected intersection.
Proof: if `blockWalk` is the primary chain, `Q_n(w) = ∑_i (β Z_i - ψ_i + ψ_{i+1})` by
`columnWalk_excess` and the telescoping sum
over `[t_m, t_{m+1})`, `β V_m = ∑_i β Z_i` (the primary is chosen iff `∑ Z_i ≤ U`); if it is the
alternative path,
`offerBlockWalk_excess` and `β V_m = β U = offerPrice`; the weights of the completion on the
traveled bonds are the physical
ones (`blockWalk_chain` (3)).
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The raw excess of the selected block walk is `β V_m + ψ_{m+1} - ψ_m` (Part V, Section 9.5). -/
theorem blockWalk_excess
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (w : AnyWalk) (g₀ w₀ g₁ w₁ : ℤ),
            blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
            primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing g) m x)
              x = some (g₀, w₀) →
            primaryNode π L ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing g) (m +
              1) x) x = some (g₁, w₁) →
            AnyWalk.excess f.h n x.1 w =
              π.value * blockPrice π L ((a : ℝ) * rowSpacing g) m x +
                gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
                  g) (m + 1) x)) (completionWorld π L .primary x) (w₁ : ℝ) -
                gaugeAt π (wall g n ((a : ℝ) * rowSpacing g) (selectedEnd π L ((a : ℝ) * rowSpacing
                  g) m x)) (completionWorld π L .primary x) (w₀ : ℝ) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hchain⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hoffer⟩ := offerBlockWalk_excess P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂, le_trans hL₁ (le_max_left _ _), ?_⟩
  intro L hL q_s hq hs g hg hnear
  obtain ⟨N₁, q₁, hchain⟩ := hchain L (le_trans (le_max_left _ _) hL) q_s hq hs g hg
    (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, hoffer⟩ := hoffer L (le_trans (le_max_right _ _) hL) q_s hq hs g hg
    (hnear.mono (min_le_right _ _))
  obtain ⟨N₃, q₃, hcolumn⟩ := columnWalk_excess P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  refine ⟨max (max N₁ N₂) N₃, q₁ * q₂ * q₃, ?_⟩
  intro n hn hd π a ha
  have hd₁ : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans
    (show (q₁ : ℕ) ∣ ((q₁ * q₂ * q₃ : ℕ+) : ℕ) from
      ⟨(q₂ : ℕ) * (q₃ : ℕ), by simp only [PNat.mul_coe]; ring⟩) hd
  have hd₂ : (q₂ : ℕ) ∣ (n : ℕ) := dvd_trans
    (show (q₂ : ℕ) ∣ ((q₁ * q₂ * q₃ : ℕ+) : ℕ) from
      ⟨(q₁ : ℕ) * (q₃ : ℕ), by simp only [PNat.mul_coe]; ring⟩) hd
  have hd₃ : (q₃ : ℕ) ∣ (n : ℕ) := dvd_trans
    (show (q₃ : ℕ) ∣ ((q₁ * q₂ * q₃ : ℕ+) : ℕ) from
      ⟨(q₁ : ℕ) * (q₂ : ℕ), by simp only [PNat.mul_coe]; ring⟩) hd
  let := worldMeasurableSpace π.U BlockLabel
  have hc := hchain n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hd₁ π a ha
  have ho := hoffer n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) hd₂ π a ha
  have hz := hcolumn n (le_trans (le_max_right _ _) hn) hd₃ π L a ha
  have hβ : π.value ≠ 0 := by
    have hmean := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have hm : 0 ≤ max (periodMean f.h π.roadA) (periodMean f.h π.roadB) :=
      le_trans hmean (le_max_left _ _)
    unfold RoadPair.value
    linarith only [hm]
  filter_upwards [hc, ho, hz] with x hx hox hzx
  intro m w g₀ w₀ g₁ w₁ hw h₀ h₁
  have hp := pairEnds_selectedPair π L ((a : ℝ) * rowSpacing g) m x
  unfold blockWalk at hw
  unfold blockPrice
  split_ifs at hw with hchoose
  · rw [min_eq_left hchoose]
    rw [← BlockWalkExcessAux.excess_congr f.h (completionWorld π L .primary x).1 x.1 w
      (hx.2.1 m w hw)]
    rw [BlockWalkExcessAux.primary_excess π L _ x hβ hzx m w hw,
      BlockWalkExcessAux.label_eq π L _ x h₀, BlockWalkExcessAux.label_eq π L _ x h₁]
  · rw [min_eq_right (le_of_not_ge hchoose)]
    have h₀' : primaryNode π L ((a : ℝ) * rowSpacing g)
        (pairEnds L m (selectedPair π L ((a : ℝ) * rowSpacing g) m x)).1 x = some (g₀, w₀) := by
      rw [hp]; exact h₀
    have h₁' : primaryNode π L ((a : ℝ) * rowSpacing g)
        (pairEnds L m (selectedPair π L ((a : ℝ) * rowSpacing g) m x)).2 x = some (g₁, w₁) := by
      rw [hp]; exact h₁
    have he := hox m _ w g₀ w₀ g₁ w₁ hw h₀' h₁'
    rw [hp] at he
    unfold offerCost
    rw [he, EReal.toReal_coe, mul_div_cancel₀ _ hβ]
    rw [BlockWalkExcessAux.excess_congr f.h _ x.1 w (hx.2.2 m _ w hw)]
    ring

end AhlbergHoffman.Strict.Improvement
