/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAux

/-!
# The mean defect of one period of a prepared copy (helpers for `copyPeriodDefect_mean`)

The excess of a prepared copy reads only traversed edges, which lie in the strip, so it is the
excess of the rule applied
to its input (`ae_forward_eq`), whose law is the input law. The potential terms cancel in the mean:
by cut covariance the
defect of the period `[X_i, X_{i+1}]` is the defect of the period `[X_0, X_1]` at a translated
world, and the potential at
`X_1` has the law of the potential at `X_0` (`integral_defect_zero`, `integral_defect_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem periodExcess_zero (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) :
    periodExcess h n ω p 0 = forwardExcess h n ω p (cutParameter p 0) (cutParameter p 1) := by
  simp [periodExcess]

/-- The excess of the zeroth period of a road is measurable in the input. -/
theorem measurable_forward_period {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U :
  PrivateField}
    (R : AdmissibleRoad P n frame d r U) (h : Plane →L[ℝ] ℝ) :
    Measurable (fun q : Config × (U.Index → U.Sample) =>
      forwardExcess h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1)) :=
  copyMeasurable_forward h n measurable_fst R.measurable_rule
    (Roads.measurable_cutParameter R.measurable_rule 0) (Roads.measurable_cutParameter
      R.measurable_rule 1)

/-- The excess of the zeroth period of an admissible road is integrable. -/
theorem integrable_forward_period {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U :
  PrivateField}
    (R : AdmissibleRoad P n frame d r U) (h : Plane →L[ℝ] ℝ) :
    Integrable (fun q : Config × (U.Index → U.Sample) =>
      forwardExcess h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1))
      (P.prod (Measure.infinitePi U.law)) := by
  have h1 := ((R.finite_period_mean 0).sub
    ((Roads.integrable_linear_cut R ((tilt n) • h) 1).sub (Roads.integrable_linear_cut R ((tilt n)
      • h) 0)))
  refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
  simp [forwardExcess, roadPeriodCost, fractionalOccurrenceCost, Roads.occurrenceOverlap,
    Roads.roadCut, mul_sub]

/-- Edges traversed by the walk lie in the strip, so the excess of the copy is that of the rule
applied to its input.
-/
theorem ae_forward_eq (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift) :
    ∀ᵐ x ∂(worldLaw P π.U Λ),
      forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1) =
        forwardExcess f.h n (copyInput π c x).1 (R.rule (copyInput π c x))
          (cutParameter (R.rule (copyInput π c x)) 0) (cutParameter (R.rule (copyInput π c x)) 1)
            := by
  filter_upwards [htrack] with x hx
  rw [copyCut_eq π c R hrule x, copyCut_eq π c R hrule x]
  rw [forwardExcess_congr_weights f.h n (ω' := mixConfig (stripEdges g n (copyDirection g c)
    c.shift) x.1
    (x.2 c.label).2) (copyWalk π c x) (fun k => (mixConfig_of_mem (hx k) _ _).symm)]
  rw [hrule x]
  have hv : ∀ m : ℤ, (translateWalk (R.rule (copyInput π c x)) c.shift).val.1 (m + (0 : ℤ)) =
      (R.rule (copyInput π c x)).val.1 m + c.shift := fun m => by
    simp only [add_zero]
    rfl
  have := forwardExcess_reindex f.h n
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2) (0 : ℤ) c.shift hv
    (cutParameter (R.rule (copyInput π c x)) 0) (cutParameter (R.rule (copyInput π c x)) 1)
  simp only [Int.cast_zero, add_zero] at this
  exact this

/-- The mean of the defect of the zeroth period of a prepared copy is the mean excess of the rule.
-/
theorem integral_defect_zero {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
      π.U.law)))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift)
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) :
    ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)
        ∂(worldLaw P π.U Λ) =
      ∫ q, forwardExcess f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q)
        1)
        ∂(P.prod (Measure.infinitePi π.U.law)) := by
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  have hpotm (s : ℝ) := copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut s)
  have hint (s : ℝ) : Integrable (fun x : World π.U Λ =>
      (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x s)).toReal)
      (worldLaw P π.U Λ) := by
    refine ⟨(hpotm s).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
      (lintegral_cutPotential_lt_top π c R hrule hqin hpot s)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hG := measurable_forward_period R f.h
  have hQae := ae_forward_eq π c R hrule htrack
  have hQint : Integrable (fun x : World π.U Λ =>
      forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)) (worldLaw P π.U
        Λ) :=
    (hqin.integrable_comp_of_integrable (integrable_forward_period R f.h)).congr
      (hQae.mono fun x hx => hx.symm)
  have hEQ : ∫ x, forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)
        ∂(worldLaw P π.U Λ) =
      ∫ q, forwardExcess f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q)
        1)
        ∂(P.prod (Measure.infinitePi π.U.law)) := by
    rw [integral_congr_ae hQae,
      ← integral_map hqin.measurable.aemeasurable hG.aestronglyMeasurable, hqin.map_eq]
  obtain ⟨z₁, hz₁⟩ := R.period_lattice
  have hz : toPlane z₁ = (n : ℝ) • (((1 : ℤ) : ℝ) • copyDirection g c) := by simpa using hz₁
  have hα : ∀ᵐ x ∂(worldLaw P π.U Λ),
      occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x 1) =
        occurrencePotential f.h n (worldShift π.U z₁ x).1 (copyWalk π c (worldShift π.U z₁ x))
          (copyCut π c (worldShift π.U z₁ x) 0) := by
    filter_upwards [ae_covariance π c R hrule hqin] with x hx
    obtain ⟨k, hv, hc⟩ := hx 1 z₁ hz
    simpa using potential_cut_reindex π c x z₁ 1 k hv hc 0
  have hmpT := measurePreserving_worldShift (P := P) (Λ := Λ) hPF π.U z₁
  have hαint : ∫ x, (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x 1)).toReal
        ∂(worldLaw P π.U Λ) =
      ∫ x, (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x 0)).toReal
        ∂(worldLaw P π.U Λ) := by
    rw [integral_congr_ae (hα.mono fun x hx => by rw [hx]),
      ← integral_map hmpT.measurable.aemeasurable (hpotm 0).aestronglyMeasurable, hmpT.map_eq]
  calc ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)
        ∂(worldLaw P π.U Λ)
      = ∫ x, (forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1) -
          (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x 1)).toReal +
          (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x 0)).toReal)
          ∂(worldLaw P π.U Λ) := rfl
    _ = _ := by
      rw [integral_add (hQint.sub' (hint 1)) (hint 0), integral_sub hQint (hint 1), hαint, hEQ]
      ring

/-- The mean of the defect of the period `[X_i, X_{i+1}]` of a prepared copy is the mean excess of
the rule.
-/
theorem integral_defect_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
      π.U.law)))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift)
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) (i : ℤ) :
    ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))
        ∂(worldLaw P π.U Λ) =
      ∫ q, forwardExcess f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q)
        1)
        ∂(P.prod (Measure.infinitePi π.U.law)) := by
  obtain ⟨z₁, hz₁⟩ := R.period_lattice
  have hz : toPlane (i • z₁) = (n : ℝ) • ((i : ℝ) • copyDirection g c) := by
    rw [toPlane_zsmul, hz₁, smul_smul, smul_smul, mul_comm]
  have hae : ∀ᵐ x ∂(worldLaw P π.U Λ),
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)) =
        occurrenceDefect f.h n (worldShift π.U (i • z₁) x).1 (copyWalk π c (worldShift π.U (i • z₁)
          x))
          (copyCut π c (worldShift π.U (i • z₁) x) 0) (copyCut π c (worldShift π.U (i • z₁) x) 1)
            := by
    filter_upwards [ae_covariance π c R hrule hqin] with x hx
    obtain ⟨k, hv, hc⟩ := hx i (i • z₁) hz
    exact defect_reindex π c x (i • z₁) i k hv hc
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  have hpotm (s : ℝ) := copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut s)
  have hD : Measurable (fun x : World π.U Λ =>
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)) :=
    ((copyMeasurable_forward f.h n measurable_fst hR (hcut 0) (hcut 1)).sub (hpotm 1)).add (hpotm 0)
  have hmpT := measurePreserving_worldShift (P := P) (Λ := Λ) hPF π.U (i • z₁)
  rw [integral_congr_ae hae,
    ← integral_map hmpT.measurable.aemeasurable hD.aestronglyMeasurable, hmpT.map_eq]
  exact integral_defect_zero hPF π c R hrule hqin htrack hpot

end AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux
