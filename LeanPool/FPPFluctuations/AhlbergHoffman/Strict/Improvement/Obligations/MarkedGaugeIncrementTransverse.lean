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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TransverseIncrementCentered
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjection
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondCongr
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeans
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementTransverseAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementTransverseAux

/-!
# The increment of the marked gauge, transverse case (Part V, Lemma 4.2, (4.4))

Source: Part V, Lemma 4.2, (4.4) (statement and the proof up to "For two parallel labels"). For an
`A`-copy `cA` at its
marked cut `i` (`X`) and a `B`-copy `cB` at its marked cut `i'` (`Y`) with distinct labels
(separately indexed private
inputs) whose nominal points are within four in `(A,B)` coordinates: `‖ψ_Y - ψ_X - P(Y) + P(X)‖₁ ≤ C
β`, uniformly
in the scale, the pair, the world index set, the copies and the cut levels. The reversed roles (`B`
at `X`, `A` at `Y`)
give the same absolute value and need no separate statement.
The proof is an assembly of auxiliary lemmas. Put `W = P(Y) - P(X)`, `G_X = 𝓒_{U_x} F_X`, `G_Y =
𝓒_{U_y} F_Y`
with `F_X = copyForward π cA · i 100`, `F_Y = copyForward π cB · i' 100` (so `ψ_X = m_X - G_X`, `ψ_Y
= m_Y - G_Y`), and `E W = m_Y - m_X`
(`anchorMeans`). Let `J = (T_X ∩ U_x) ∪ (T_Y ∩ U_y)` with `T_X`, `T_Y` the radius-`11` tubes of the
nominal segments over the levels
`[i - 6, i + 101]`, `[i' - 6, i' + 101]`; the lines meet at `o` with `|i - tA| ≤ 4`, `|i' - tB| ≤
4`. (1) near part: the tubes of the near trip lie in `J`
(coordinates: within `6 + 15 < 40` of the cuts), so `‖(W - E W) - 𝓒_J W‖₁ ≤ C₁ β` by
`transverseIncrement_centered` (part 1, `ρ = 4`). (2)
`W = ΔX - ΔY + W'` with `ΔX = P(cA at i + 100) - P(cA at i) = F_X - D_X` (`D_X = occurrenceDefect`,
`≥ 0` by `coveringDefect_pathwise`, mean `≤ 100 (β - 1)` by `coveringDefect_mean`),
`W' = P(cB at i' + 100) - P(cA at i + 100)`. (3) `𝓒_J F_X = 𝓒_{U_x} F_X = G_X` almost surely
(`copyWindow_local`, with `lo = i`, `hi = i + 100`,
and `centeredCond_congr`: `T_Y ∩ T_X' ⊂ U_x` since the tubes meet only within `15` of `o`, so `J ∩
T_X' = U_x ∩ T_X'`), likewise for `Y`.
(4) `‖𝓒_J D_X‖₁ ≤ 200 β` (`centeredCond_L1`, `coveringDefect_mean`) and `‖𝓒_J W'‖₁ ≤ C₂ β`
(`exteriorProjection`, as `J` lies in the `(A,B)` ball of radius `45`
about the nominal point of `cA` at level `i`). Then `(W - E W) - (G_X - G_Y) = [(W - E W) - 𝓒_J W] -
𝓒_J D_X + 𝓒_J D_Y + 𝓒_J W'` has `L¹` norm at most `C β`, and
`ψ_Y - ψ_X - W = -[(W - E W) - (G_X - G_Y)]`. No fresh labels are needed (the conditioning is by
location). The hypothesis `cA.label ≠ cB.label` is not used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Prices at neighboring cuts of an `A`-road and a `B`-road with distinct labels, nominal points
within four (Part V, Lemma 4.2, (4.4)). Uniform over the initial direction neighborhoods (Part V,
Section 3.2 and Lemma 4.2) and in `s` (Part V, Section 4; needed by
`periodSlope_mean`, Part V, Section 8.1, and by `costBounds`, `gaugeTail` for every `s < 1/4`). -/
theorem markedGauge_increment_transverse
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (cA cB : RoadCopy Λ) (i i' : ℤ),
      cA.isB = false → cB.isB = true → cA.label ≠ cB.label →
      ‖abCoord g (copyNominal g n cB i' - copyNominal g n cA i)‖ ≤ 4 →
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal
          |markedGauge π cB x i' - markedGauge π cA x i -
            ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
              (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)|
          ∂(worldLaw P π.U Λ) ≤
        ENNReal.ofReal (C * π.value) := by
  obtain ⟨δ₁, hδ₁, hTr⟩ := transverseIncrement_centered P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨C₁, hC₁, hTr'⟩ := hTr 4
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hEx⟩ := exteriorProjection P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₁ + C₂ + 400, by positivity, fun g hg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hTr' g (hg.mono (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hEx g (hg.mono (min_le_right _ _))
  obtain ⟨N₃, hN₃⟩ := copyWindow_local P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨max (max N₁ N₂) N₃, fun n hn π Λ cA cB i i' hcA hcB _ hnear => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_max_right _ _) hn
  let _ := worldMeasurableSpace π.U Λ
  have hprob := isProbabilityMeasure_worldLaw P π.U Λ
  -- the region `J = (T_X ∩ U_x) ∪ (T_Y ∩ U_y)` and the crossing of the two nominal lines
  obtain ⟨o, hoA, hoB, hiA, hiB⟩ :=
    MarkedGaugeIncrementTransverseAux.exists_crossing g n cA cB i i' hcA hcB hnear
  obtain ⟨J, hJ⟩ : ∃ J : Set Plane, J = MarkedGaugeIncrementTransverseAux.region g n cA cB i i' :=
  ⟨_, rfl⟩
  -- (1) the near part
  have hnearL1 := (hN₁ n hn₁ π cA cB o i i' J hcA hcB hoA hoB hiA hiB).1 (by
    rw [hJ]
    exact Set.union_subset
      ((MarkedGaugeIncrementTransverseAux.tube_near_subset g n cA i _ hiA).trans
      Set.subset_union_left)
      ((MarkedGaugeIncrementTransverseAux.tube_near_subset g n cB i' _ hiB).trans
      Set.subset_union_right))
  -- (4) the exterior part
  have hextL1 := hN₂ n hn₂ π cA cB i i' J hcA hcB hnear (by
    rw [hJ]
    exact MarkedGaugeIncrementTransverseAux.region_subset_ball g n cA cB i i' hnear)
  -- measurability and integrability
  have hint : ∀ (c : RoadCopy Λ) (t : ℤ),
      Integrable (ExteriorProjectionAux.pot π c (t : ℝ)) (worldLaw P π.U Λ) :=
    fun c t => (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π c t).1
  have hintShift : ∀ (c : RoadCopy Λ) (t : ℤ),
      Integrable (ExteriorProjectionAux.pot π c ((t : ℝ) + 100)) (worldLaw P π.U Λ) := by
    intro c t
    have h := hint c (t + 100)
    push_cast at h
    exact h
  have hDX := MarkedGaugeIncrementTransverseAux.integrable_defect F hPF p hp hMoment hAtom hμ π cA i
  have hDY :=
    MarkedGaugeIncrementTransverseAux.integrable_defect F hPF p hp hMoment hAtom hμ π cB i'
  have hForward (c : RoadCopy Λ) (j : ℤ)
      (hD : Integrable (MarkedGaugeIncrementTransverseAux.defect π c j) (worldLaw P π.U Λ)) :
      Integrable (fun w => copyForward π c w j 100) (worldLaw P π.U Λ) := by
    have e : (fun w => copyForward π c w j 100) = fun w =>
        MarkedGaugeIncrementTransverseAux.defect π c j w +
          ExteriorProjectionAux.pot π c ((j : ℝ) + 100) w -
          ExteriorProjectionAux.pot π c j w := by
      funext w
      rw [MarkedGaugeIncrementTransverseAux.defect_eq]
      ring
    rw [e]
    exact (hD.add (hintShift c j)).sub (hint c j)
  have hFX := hForward cA i hDX
  have hFY := hForward cB i' hDY
  have hW' : Integrable (fun w => ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w -
      ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w) (worldLaw P π.U Λ) :=
    (hintShift cB i').sub (hintShift cA i)
  -- (3) the gauges are the centered projections onto `J`
  have hlocX := MarkedGaugeIncrementTransverseAux.forward_local_ae π cA i
    (hN₃ n hn₃ π cA (i : ℝ) ((i : ℝ) + 100))
  have hlocY := MarkedGaugeIncrementTransverseAux.forward_local_ae π cB i'
    (hN₃ n hn₃ π cB (i' : ℝ) ((i' : ℝ) + 100))
  have hgX := centeredCond_congr P F hPF π.U (gaugeWindow g n cA i) J
    (MarkedGaugeIncrementTransverseAux.tube g n cA ((i : ℝ) - 1) ((i : ℝ) + 100 + 1))
    (fun y => copyForward π cA y i 100) (by
      rw [hJ]
      exact (MarkedGaugeIncrementTransverseAux.region_inter_tubeA g n cA cB i i' hcA hcB
      hnear).symm) hlocX
  have hgY := centeredCond_congr P F hPF π.U (gaugeWindow g n cB i') J
    (MarkedGaugeIncrementTransverseAux.tube g n cB ((i' : ℝ) - 1) ((i' : ℝ) + 100 + 1))
    (fun y => copyForward π cB y i' 100) (by
      rw [hJ]
      exact (MarkedGaugeIncrementTransverseAux.region_inter_tubeB g n cA cB i i' hcA hcB
      hnear).symm) hlocY
  -- the linear decomposition of the increment
  have h5 := MarkedGaugeIncrementTransverseAux.centeredCond_five_ae F hPF π.U J
    (fun w => ExteriorProjectionAux.pot π cB i' w - ExteriorProjectionAux.pot π cA i w)
    (fun w => copyForward π cA w i 100) (MarkedGaugeIncrementTransverseAux.defect π cA i)
    (fun w => copyForward π cB w i' 100) (MarkedGaugeIncrementTransverseAux.defect π cB i')
    (fun w => ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w -
      ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w)
    (MarkedGaugeIncrementTransverseAux.increment_eq π cA cB i i') hFX hDX hFY hDY hW'
  -- the mean of the increment
  have hmA := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π cA i
  have hmB := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π cB i'
  have hEW : ∫ y, (ExteriorProjectionAux.pot π cB i' y - ExteriorProjectionAux.pot π cA i y)
      ∂(worldLaw P π.U Λ) = anchorOffset π true := by
    have h1 : ∫ y, ExteriorProjectionAux.pot π cB i' y ∂(worldLaw P π.U Λ) = anchorMean π true := by
      have := hmB.2
      rw [hcB] at this
      exact this
    have h2 : ∫ y, ExteriorProjectionAux.pot π cA i y ∂(worldLaw P π.U Λ) = anchorMean π false := by
      have := hmA.2
      rw [hcA] at this
      exact this
    rw [integral_sub (hint cB i') (hint cA i), h1, h2]
    rfl
  have hoff : anchorOffset π false = 0 := by
    unfold anchorOffset
    ring
  -- measurability of the pieces
  have hWm : Measurable (fun w : World π.U Λ => ExteriorProjectionAux.pot π cB i' w -
      ExteriorProjectionAux.pot π cA i w) :=
    (ExteriorProjectionAux.measurable_pot π cB _).sub (ExteriorProjectionAux.measurable_pot π cA _)
  have hW'm : Measurable (fun w : World π.U Λ => ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w -
      ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w) :=
    (ExteriorProjectionAux.measurable_pot π cB _).sub (ExteriorProjectionAux.measurable_pot π cA _)
  -- the `L¹` bounds of the four pieces
  have hDefectL1 (c : RoadCopy Λ) (j : ℤ) :
      ∫⁻ x, ENNReal.ofReal |centeredCond P J (MarkedGaugeIncrementTransverseAux.defect π c j) x|
          ∂(worldLaw P π.U Λ) ≤ 2 * ENNReal.ofReal (100 * (π.value - 1)) := by
    refine (centeredCond_L1 P F hPF π.U J _
      (MarkedGaugeIncrementTransverseAux.measurable_defect π c j)).trans ?_
    gcongr
    exact MarkedGaugeIncrementTransverseAux.lintegral_defect_le F hPF p hp hMoment hAtom hμ π c j
  have hbL1 := hDefectL1 cA i
  have hcL1 := hDefectL1 cB i'
  have haL1 : ∫⁻ x, ENNReal.ofReal |(ExteriorProjectionAux.pot π cB i' x - ExteriorProjectionAux.pot
  π cA i x) -
      ∫ y, (ExteriorProjectionAux.pot π cB i' y - ExteriorProjectionAux.pot π cA i y) ∂(worldLaw P
      π.U Λ) -
      centeredCond P J (fun w => ExteriorProjectionAux.pot π cB i' w - ExteriorProjectionAux.pot π
      cA i w) x|
      ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C₁ * π.value) := hnearL1
  have hdL1 : ∫⁻ x, ENNReal.ofReal |centeredCond P J (fun w => ExteriorProjectionAux.pot π cB ((i' :
  ℝ) + 100) w -
      ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w) x| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (C₂ * π.value) := hextL1
  -- the pointwise comparison
  have hle : ∀ᵐ x ∂(worldLaw P π.U Λ),
      |markedGauge π cB x i' - markedGauge π cA x i -
        (ExteriorProjectionAux.pot π cB i' x - ExteriorProjectionAux.pot π cA i x)| ≤
      |(ExteriorProjectionAux.pot π cB i' x - ExteriorProjectionAux.pot π cA i x) -
        ∫ y, (ExteriorProjectionAux.pot π cB i' y - ExteriorProjectionAux.pot π cA i y) ∂(worldLaw P
        π.U Λ) -
        centeredCond P J (fun w => ExteriorProjectionAux.pot π cB i' w - ExteriorProjectionAux.pot π
        cA i w) x| +
      |centeredCond P J (MarkedGaugeIncrementTransverseAux.defect π cA i) x| +
      |centeredCond P J (MarkedGaugeIncrementTransverseAux.defect π cB i') x| +
      |centeredCond P J (fun w => ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w -
        ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w) x| := by
    filter_upwards [hgX, hgY, h5] with x hx hy h5x
    have e1 : markedGauge π cA x i = 0 - centeredCond P J (fun y => copyForward π cA y i 100) x :=
    by
      unfold markedGauge
      rw [hcA, ← hx, hoff]
    have e2 : markedGauge π cB x i' = (∫ y, (ExteriorProjectionAux.pot π cB i' y -
        ExteriorProjectionAux.pot π cA i y) ∂(worldLaw P π.U Λ)) -
        centeredCond P J (fun y => copyForward π cB y i' 100) x := by
      unfold markedGauge
      rw [hcB, ← hy, hEW]
    rw [e1, e2]
    set b := centeredCond P J (MarkedGaugeIncrementTransverseAux.defect π cA i) x with hb
    set c := centeredCond P J (MarkedGaugeIncrementTransverseAux.defect π cB i') x with hc
    set d := centeredCond P J (fun w => ExteriorProjectionAux.pot π cB ((i' : ℝ) + 100) w -
      ExteriorProjectionAux.pot π cA ((i : ℝ) + 100) w) x with hd
    set a := (ExteriorProjectionAux.pot π cB i' x - ExteriorProjectionAux.pot π cA i x) -
      ∫ y, (ExteriorProjectionAux.pot π cB i' y - ExteriorProjectionAux.pot π cA i y) ∂(worldLaw P
      π.U Λ) -
      centeredCond P J (fun w => ExteriorProjectionAux.pot π cB i' w - ExteriorProjectionAux.pot π
      cA i w) x
      with ha
    rw [abs_le]
    constructor <;>
      linarith [h5x, neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b, neg_abs_le c,
      le_abs_self c,
        neg_abs_le d, le_abs_self d]
  -- the `L¹` bound
  have hQ := MarkedGaugeIncrementTransverseAux.lintegral_four_le (worldLaw P π.U Λ)
    ((hWm.sub measurable_const).sub (copyMeasurable_centered π J hWm))
    (copyMeasurable_centered π J (MarkedGaugeIncrementTransverseAux.measurable_defect π cA i))
    (copyMeasurable_centered π J (MarkedGaugeIncrementTransverseAux.measurable_defect π cB i')) hle
  exact hQ.trans ((add_le_add (add_le_add (add_le_add haL1 hbL1) hcL1) hdL1).trans
    (MarkedGaugeIncrementTransverseAux.sum_bound C₁ C₂ π.value hC₁.le hC₂.le))

end AhlbergHoffman.Strict.Improvement
