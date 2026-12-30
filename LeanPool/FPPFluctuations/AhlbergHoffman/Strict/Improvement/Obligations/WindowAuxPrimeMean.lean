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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxPrimeMeanAuxSum

/-!
# The auxiliary sum with the deficit has mean `O(β + n^ξ)`

Source: Part V, Section 4.3 (`E|q| ≤ β + 2 E K_n`, `E K_n ≤ C_s n^ξ`, "the centered conditional
expectation in `(found:gauge-formula)` has absolute mean at most twice the absolute
mean of the forward excess of 100 periods", `|m_B| ≤ C_s (β + n^ξ)`), `ξ = 9/10`. With `A'` the
auxiliary sum of `windowRaw_le_aux` and the box `{|z_i - n o_i| ≤ C₁ n}`
(`C₁` at least a threshold `C₁₀(m, L, ρ)`): `∫⁻ A' ≤ ofReal (C (β + n^{9/10}))`. Proof: the box
contains the windows (`windowInBox`), so `q ≥ -K` and `E|q| ≤ E q + 2 E K`
with `E q = E D + E[P(i+1) - P(i)] ≤ β - 1` (`coveringDefect_mean`, `anchorMeans`); likewise `E|F| ≤
100 β + 2 E K` for `F = copyForward π c · i 100`; `E K ≤ C n^{9/10}`
(`metric_lowerDeficit_mean`); `|ψ_{c,i}| ≤ |m_d| + |𝓒_{U_x} F|`, `E|𝓒_{U_x} F| ≤ 2 E|F|`
(`centeredCond_L1`), and `|m_d| ≤ C (β + n^{9/10})` (`anchorOffset_bound`).
`C` depends on `s` (the paper's `C_s`) and on `C₁`; the threshold `C₁₀` and the neighborhood `δ₀` do
not .
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The auxiliary sum with the lower deficit has mean `O(β + n^{9/10})` (Part V, Section 4.3).
Uniform over the initial direction neighborhoods
(Part V, Sections 3.2 and 4.3). -/
theorem windowAux'_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : ℕ) (L ρ : ℝ), ∃ C₁₀ : ℝ, 0 < C₁₀ ∧ ∀ C₁ : ℝ, C₁₀ ≤ C₁ →
    ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (S : Finset (RoadCopy Λ)) (o :
    Plane)
      (lo hi : RoadCopy Λ → ℝ),
      S.card ≤ m →
      (∀ c ∈ S, lo c ≤ hi c ∧ hi c - lo c ≤ L ∧
        ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      let a : Plane := (n : ℝ) • o
      let K : Config → ℝ≥0∞ := fun ω =>
        ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
              C₁ * (n : ℝ))},
            ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
                (metricGraphPassageTime ω xy.val.1 xy.val.2
            : ℝ))
      let A' : World π.U Λ → ℝ≥0∞ := fun x =>
        ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
          (2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
            2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * K x.1)
      ∫⁻ x, A' x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) := by
  classical
  obtain ⟨δr, hδr, R, hR, hraw⟩ :=
    WindowAuxPrimeMeanAux.raw_uniform F hPF p hp hMoment hAtom hμ
  obtain ⟨δa, hδa, hanchor⟩ := anchorOffset_bound P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δr δa, lt_min hδr hδa, fun m L _ρ => ⟨1, one_pos, ?_⟩⟩
  intro C₁ hC₁ s
  obtain ⟨A, hA, hanchor⟩ := hanchor s
  obtain ⟨D₀, hD₀⟩ := metric_lowerDeficit_mean P F hPF p hp hMoment hAtom μ hμ C₁
    (lt_of_lt_of_le one_pos hC₁)
  let D : ℝ := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  let E : ℝ := 3 * (A + 2 * R) + 2 * R + 2 * D
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let C : ℝ := (m : ℝ) * (|L| + 2) * E + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hgs hg
  obtain ⟨Nr, hNr⟩ := hraw g (WindowAuxPrimeMeanAux.near_mono (min_le_left _ _) hg)
  obtain ⟨Na, hNa⟩ := hanchor g hgs (WindowAuxPrimeMeanAux.near_mono (min_le_right _ _) hg)
  refine ⟨max Nr Na, ?_⟩
  intro n hn π Λ S o lo hi hS hwindow
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  let T : ℝ := π.value + (n : ℝ) ^ (9 / 10 : ℝ)
  have hβ : 0 ≤ π.value := by
    have h := GridJourneyCondMeanAux.one_le_value hPF p hp hMoment hAtom hμ π
    linarith only [h]
  have hr : 0 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hT : 0 ≤ T := add_nonneg hβ hr
  have hK₀ : ∫⁻ ω, WindowAuxPrimeMeanAux.deficit μ n ((n : ℝ) • o) C₁ ω ∂P ≤
      ENNReal.ofReal (D * T) := by
    refine (hD₀ n n.pos ((n : ℝ) • o)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc D₀ * (n : ℝ) ^ (9 / 10 : ℝ) ≤ D * (n : ℝ) ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left D₀ 0) hr
      _ ≤ D * T := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hβ) hD
  have hK := WindowAuxPrimeMeanAux.deficit_world_bound (Λ := Λ) π ((n : ℝ) • o) C₁ (D * T) hK₀
  have hraw' := hNr n ((le_max_left Nr Na).trans hn) π (Λ := Λ)
  have ha := hNa n ((le_max_right Nr Na).trans hn) π
  let H : RoadCopy Λ → ℤ → World π.U Λ → ℝ≥0∞ := fun c i x =>
    2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
      2 * ENNReal.ofReal |copyForward π c x i 1| +
        2 * WindowAuxPrimeMeanAux.deficit μ n ((n : ℝ) • o) C₁ x.1
  have hHm : ∀ c i, Measurable (H c i) := by
    intro c i
    have hm (k : ℤ) := (WindowAuxPrimeMeanAux.measurable_abs_real
    (WindowAuxPrimeMeanAux.measurable_gauge F hPF π c k)).ennreal_ofReal
    have hq := (WindowAuxPrimeMeanAux.measurable_abs_real (WindowAuxPrimeMeanAux.measurable_forward
    π c i 1)).ennreal_ofReal
    have hk := (WindowAuxPrimeMeanAux.measurable_deficit (μ := μ) (n := n) ((n : ℝ) • o) C₁).comp
      (measurable_fst : Measurable (Prod.fst : World π.U Λ → Config))
    exact (((measurable_const.mul (hm i)).add (hm (i + 1))).add
      (measurable_const.mul hq)).add (measurable_const.mul hk)
  have hH : ∀ c i, ∫⁻ x, H c i x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (E * T) := by
    intro c i
    exact WindowAuxPrimeMeanAux.term_bound F hPF π ((n : ℝ) • o)
      C₁ A R D T hA.le hR.le hD hT ha hraw' hK c i
  have hsum := WindowAuxPrimeMeanAux.sum_bound π S lo hi m L E T hE hT hS
    (fun c hc => ⟨(hwindow c hc).1, (hwindow c hc).2.1⟩) H hHm hH
  exact hsum.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hT))

end AhlbergHoffman.Strict.Improvement
