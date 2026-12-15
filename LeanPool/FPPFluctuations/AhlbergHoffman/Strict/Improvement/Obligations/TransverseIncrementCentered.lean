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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.NetworkComparison
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeans
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TransverseIncrementCenteredAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TransverseIncrementCenteredAux

/-!
# Centered projection of a transverse potential increment

Source: Part V, Section 4.2 and (4.5) ("It approximates `W` in `L¹` to `Cβ`. Consequently `‖W - E W
- 𝓒_I W‖₁ ≤ 2Cβ`") for a
region `R` containing the support of the near trip, and Part V, (4.5) ("this exterior trip gives
`‖𝓒_I(P(Y') - P(X'))‖₁ ≤ Cβ`", all
its inputs miss `I`) for a region disjoint from it. Let `W = P(cB at i') - P(cA at i)` (the
potentials at the two marked cuts,
`toReal`) for an `A`-copy and a `B`-copy whose nominal lines meet at `o` with cut levels within `ρ`
of the crossing parameters.
Let `Tub` be the union of the radius-`11` tubes of the two copies over the levels `[min(i, tA - 1) -
1, max(i, tA + 1) + 1]` and
`[min(i', tB - 1) - 1, max(i', tB + 1) + 1]`. Then, with `C` depending on `ρ` only (uniform over the
initial neighborhoods and
small `s`, as `networkComparison`): (1) if `Tub ⊆ R` then `‖(W - E W) - 𝓒_R W‖₁ ≤ C β`; (2) if `Tub
∩ R = ∅` then `‖𝓒_R W‖₁ ≤ C β`.
Proof: `W` is integrable (`anchorMeans`), the signed trip `T` of `networkComparison` has
`‖W - T‖₁ ≤ C' β`, `T` is `Tub`-local (`crossingTrip_local`). (1) `𝓒_R T = T - E T` as `T` is
`R`-local, so
`W - E W - 𝓒_R W = (W - T) - E(W - T) - 𝓒_R(W - T)`; (2) `T (mergeWorld R x y) = T y` for `R`
disjoint from `Tub`, so `𝓒_R T = 0`.
Both use `centeredCond_L1` for `W - T` and `mergeWorld_measurePreserving`. Used by
`markedGauge_increment_transverse` and `exteriorProjection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Centered projection of the potential increment between two transverse marked cuts (Part V,
Section 4.2 and (4.5)). Uniform over the
initial direction neighborhoods (Part V, Section 3.2 and Lemma 4.2). -/
theorem transverseIncrement_centered
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane)
      (i i' : ℤ) (R : Set Plane),
      cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      |(i : ℝ) - copyParameterAt g n cA o| ≤ ρ → |(i' : ℝ) - copyParameterAt g n cB o| ≤ ρ →
      letI := worldMeasurableSpace π.U Λ
      let W : World π.U Λ → ℝ := fun x => (occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut
      π cB x i')).toReal - (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x
      i)).toReal
      ({y : Plane | ∃ t ∈ Icc (min (i : ℝ) (copyParameterAt g n cA o - 1) - 1) (max (i : ℝ)
      (copyParameterAt g n cA o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cA t)‖ ≤
      11} ∪
          {y : Plane | ∃ t ∈ Icc (min (i' : ℝ) (copyParameterAt g n cB o - 1) - 1) (max (i' : ℝ)
          (copyParameterAt g n cB o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cB t)‖
          ≤ 11} ⊆ R →
        ∫⁻ x, ENNReal.ofReal |W x - ∫ y, W y ∂(worldLaw P π.U Λ) - centeredCond P R W x|
          ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * π.value)) ∧
      (Disjoint ({y : Plane | ∃ t ∈ Icc (min (i : ℝ) (copyParameterAt g n cA o - 1) - 1) (max (i :
      ℝ) (copyParameterAt g n cA o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cA t)‖ ≤
      11} ∪
          {y : Plane | ∃ t ∈ Icc (min (i' : ℝ) (copyParameterAt g n cB o - 1) - 1) (max (i' : ℝ)
          (copyParameterAt g n cB o + 1) + 1), ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n cB t)‖
          ≤ 11}) R →
        ∫⁻ x, ENNReal.ofReal |centeredCond P R W x| ∂(worldLaw P π.U Λ) ≤
          ENNReal.ofReal (C * π.value)) := by
  obtain ⟨δ₀, hδ₀, hnet⟩ := networkComparison P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun ρ => ?_⟩
  obtain ⟨C₁, hC₁, hC₁'⟩ := hnet ρ
  refine ⟨4 * C₁, by positivity, fun g hg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hC₁' g hg
  obtain ⟨N₂, hN₂⟩ := crossingTrip_local P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨max N₁ N₂, fun n hn π Λ cA cB o i i' R hcA hcB hoA hoB hiA hiB => ?_⟩
  let _ := worldMeasurableSpace π.U Λ
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- the near trip approximates the increment in `L¹`
  have hnear := hN₁ n hn₁ π cA cB o i i' hcA hcB hoA hoB hiA hiB
  -- measurability and integrability of the increment, measurability of the trip
  have hWm := TransverseIncrementCenteredAux.measurable_increment π cA cB i i'
  have hTm := TransverseIncrementCenteredAux.measurable_trip π cA cB o i i'
  have hWi : Integrable (fun x : World π.U Λ =>
      (occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
        (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)
      (worldLaw P π.U Λ) :=
    (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π cB i').1.sub
      (anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π cA i).1
  have hWT : ∫⁻ x, ENNReal.ofReal
      |TransverseIncrementCenteredAux.trip π cA cB o i i' x -
        ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
          (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)|
      ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C₁ * π.value) := hnear
  have hε : ENNReal.ofReal (C₁ * π.value) ≠ ∞ := ENNReal.ofReal_ne_top
  have h4 : ENNReal.ofReal (4 * C₁ * π.value) = 4 * ENNReal.ofReal (C₁ * π.value) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    simp
  refine ⟨fun hsub => ?_, fun hdisj => ?_⟩
  · -- the trip is local to the tubes, hence to `R`
    have hloc := hN₂ n hn₂ π cA cB o i i' R hcA hcB hoA hoB hsub
    rw [h4]
    exact TransverseIncrementCenteredAux.centered_sub_le_of_local P F hPF R _ _ hWm hWi hTm hε
      hWT hloc
  · -- the trip is local to the tubes, hence has zero centered projection onto `R`
    have hloc := hN₂ n hn₂ π cA cB o i i' _ hcA hcB hoA hoB (subset_refl _)
    have hzero := SameRoadIncrementFarAux.centeredCond_eq_zero_of_local P F hPF π.U R _
      hdisj.symm.inter_eq (TransverseIncrementCenteredAux.trip π cA cB o i i') hloc
    refine le_trans
      (TransverseIncrementCenteredAux.centered_le_of_zero P F hPF R _ _ hWm hWi hTm hε hWT hzero) ?_
    rw [h4]
    gcongr
    norm_num

end AhlbergHoffman.Strict.Improvement
