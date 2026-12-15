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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkIntegrableAux

/-!
# Integrable raw cost of the block walks

Source: Part V, Section 9.5 ("Its raw cost is at most the sum of the raw costs of the primary
crossings on that interval because both prices have identical endpoint corrections. In turn the
latter is bounded by the raw travel on `G`
between the same intersections. These portions lie in a bounded number of integrable complete
periods at fixed `n`. Thus selected raw costs and raw prefixes are integrable."). Ingredient of the
field `finite_period_mean` of the
output road (`blockRoadA`): the raw cost `∑ ω(e)` of the selected block walk in the physical weights
is integrable, for every block `m` (the raw cost of every partial walk of it is at most this, the
weights being nonnegative;
the period cost `roadPeriodCost` of the output road is bounded by the sum over the `≤ D/b + 2`
blocks meeting the period).
For `L ≥ L₀`, `n` large, a phase `a σ`: `x ↦ walkCost x.1 w.2.2` (`0` if there is no walk) is
integrable.
Proof: by `blockWalk_excess`, `walkCost = Q_n + tilt · h(Δ)` with `Δ` the displacement of the block
(`|Δ| ≤ C` by the tracking and the ends) and `Q_n = β V_m + ψ_{m+1} - ψ_m`; `V_m` is integrable
(`blockPrice_integrable`) and the gauges at the two
selected intersections are integrable (`markedGauge_mean`, `periodSlope_mean`, `costBounds`: a gauge
at an occurrence is `ψ_i` plus a corrected cost). Measurability: `blockWalk_measurable`.
Uniform over the initial direction neighborhoods (Part V, Section 9.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The raw cost of the selected block walk in the physical weights is integrable (Part V, Section
9.5).
-/
theorem blockWalk_integrable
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
          ∀ m : ℤ, Integrable (fun x : World π.U BlockLabel =>
            (blockWalk π L ((a : ℝ) * rowSpacing g) m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2
              : ℝ)))
              (worldLaw P π.U BlockLabel) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hexc⟩ := blockWalk_excess P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hmeas⟩ := blockWalk_measurable P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, hL₃, hprice⟩ := blockPrice_integrable P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₄, hδ₄, L₄, hL₄, hchain⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    max (max L₁ L₂) (max L₃ L₄), le_trans hL₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L hL q_s hq hs g hg hnear
  have hL₁' : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₂' : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL₃' : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL₄' : L₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hs' : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hs
  obtain ⟨N₁, q₁, h1⟩ := hexc L hL₁' q_s hq hs g hg
    (hnear.mono ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, q₂, h2⟩ := hmeas L hL₂' q_s hq hs g hg
    (hnear.mono ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨N₃, q₃, h3⟩ := hprice L hL₃' q_s hq g hg hs'
    (hnear.mono ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨N₄, q₄, h4⟩ := hchain L hL₄' q_s hq hs g hg
    (hnear.mono ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), q₁ * q₂ * q₃ * q₄, ?_⟩
  intro n hn hd π a ha m
  obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := BlockWalkIntegrableAux.pnat_dvd q₁ q₂ q₃ q₄ n hd
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hN₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let := π.U.sampleMeasurable
  have e1 := h1 n hN₁ hd₁ π a ha
  have e2 := h2 n hN₂ hd₂ π a ha
  have e3 := h3 n hN₃ hd₃ π a ha
  have e4 := h4 n hN₄ hd₄ π a ha
  have hFm : Measurable (fun x : World π.U BlockLabel =>
      (blockWalk π L ((a : ℝ) * rowSpacing g) m x).elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 :
        ℝ))) := by
    let _ : MeasurableSpace (Option AnyWalk) := ⊤
    have : MeasurableSingletonClass (Option AnyWalk) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    refine copyMeasurable_select (k := blockWalk π L ((a : ℝ) * rowSpacing g) m) (e2 m).2
      (F := fun o x => o.elim (0 : ℝ) (fun w => (walkCost x.1 w.2.2 : ℝ))) ?_
    intro o
    cases o with
    | none => exact measurable_const
    | some w =>
      exact (AhlbergHoffman.Shape.measurable_walkCost w.2.2).coe_nnreal_real.comp measurable_fst
  have hL0 : 0 < L := by omega
  refine BlockWalkIntegrableAux.integrable_main π L hL0 _ m hFm (e3 m).2
    (e1.mono fun x hx w g₀ w₀ g₁ w₁ hw h₀ h₁ => hx m w g₀ w₀ g₁ w₁ hw h₀ h₁)
    (e4.mono fun x hx => ?_)
    (fun c i => (markedGauge_mean P F hPF p hp hMoment hAtom μ hμ f g n π c i).1)
    (fun c i => MarkedGaugeMeanAux.integrable_copyForward F hPF p hp hMoment hAtom hμ π c i 1)
    (completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary)
    (fun c => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c)
  obtain ⟨w, hw, -, h₁, h₂⟩ := hx.1 m
  exact ⟨w, hw, h₁, h₂⟩

end AhlbergHoffman.Strict.Improvement
