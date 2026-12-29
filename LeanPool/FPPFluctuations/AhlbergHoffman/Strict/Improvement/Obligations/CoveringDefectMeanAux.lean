/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAuxMain

/-!
# Helpers for `coveringDefect_mean`

For a prepared copy `c` of an admissible road `R` in a world, the defect of each complete period is
integrable
(`integrable_defect`), so, being nonnegative, its lower integral is the integral
(`lintegral_defect_eq`). The pathwise
covering bound of `coveringDefect_pathwise` bounds the supremum of the defects of all forward
subintervals of the window `[i₀, i₁)` by the sum
of the period defects; integrating, each of the `i₁ - i₀` periods contributes its mean
(`covering_mean_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.CoveringDefectMeanAux

open AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux (copyInput)

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The potential at a cut of a prepared copy is integrable. -/
theorem integrable_cutPotential (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
      π.U.law)))
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) (t : ℝ) :
    Integrable (fun x : World π.U Λ =>
      (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x t)).toReal) (worldLaw P π.U Λ)
        := by
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  refine ⟨(copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut
    t)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (CopyPeriodDefectMeanAux.lintegral_cutPotential_lt_top π c R hrule hqin hpot t)
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- The defect of the zeroth period of a prepared copy is integrable. -/
theorem integrable_defect_zero (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
      π.U.law)))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift)
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) :
    Integrable (fun x : World π.U Λ =>
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1))
      (worldLaw P π.U Λ) := by
  have hQae := CopyPeriodDefectMeanAux.ae_forward_eq π c R hrule htrack
  have hQint : Integrable (fun x : World π.U Λ =>
      forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x 0) (copyCut π c x 1)) (worldLaw P π.U
        Λ) :=
    (hqin.integrable_comp_of_integrable (CopyPeriodDefectMeanAux.integrable_forward_period R
      f.h)).congr
      (hQae.mono fun x hx => hx.symm)
  exact (hQint.sub (integrable_cutPotential π c R hrule hqin hpot 1)).add
    (integrable_cutPotential π c R hrule hqin hpot 0)

/-- The defect of each complete period of a prepared copy is integrable. -/
theorem integrable_defect {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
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
    Integrable (fun x : World π.U Λ =>
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)))
      (worldLaw P π.U Λ) := by
  obtain ⟨z₁, hz₁⟩ := R.period_lattice
  have hz : toPlane (i • z₁) = (n : ℝ) • ((i : ℝ) • copyDirection g c) := by
    rw [CopyPeriodDefectMeanAux.toPlane_zsmul, hz₁, smul_smul, smul_smul, mul_comm]
  have hae : ∀ᵐ x ∂(worldLaw P π.U Λ),
      occurrenceDefect f.h n (worldShift π.U (i • z₁) x).1 (copyWalk π c (worldShift π.U (i • z₁)
        x))
          (copyCut π c (worldShift π.U (i • z₁) x) 0) (copyCut π c (worldShift π.U (i • z₁) x) 1) =
        occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)) := by
    filter_upwards [CopyPeriodDefectMeanAux.ae_covariance π c R hrule hqin] with x hx
    obtain ⟨k, hv, hc⟩ := hx i (i • z₁) hz
    exact (CopyPeriodDefectMeanAux.defect_reindex π c x (i • z₁) i k hv hc).symm
  have hmpT := CopyPeriodDefectMeanAux.measurePreserving_worldShift (P := P) (Λ := Λ) hPF π.U (i •
    z₁)
  exact (hmpT.integrable_comp_of_integrable (integrable_defect_zero π c R hrule hqin htrack
    hpot)).congr hae

/-- The lower integral of the positive part of the defect of a period is the ordinary integral, when
the defect is
almost surely nonnegative. -/
theorem lintegral_defect_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
    π.U.law)))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift)
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) (i : ℤ)
    (hnn : ∀ᵐ x ∂(worldLaw P π.U Λ),
      0 ≤ occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))) :
    ∫⁻ x, ENNReal.ofReal
        (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)))
        ∂(worldLaw P π.U Λ) =
      ENNReal.ofReal (∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i)
        (copyCut π c x (i + 1)) ∂(worldLaw P π.U Λ)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_defect hPF π c R hrule hqin htrack hpot i)
  hnn).symm

/-- The expected supremum of the defects of the forward subintervals of the window `[i₀, i₁)` is at
most the number of
periods times the common mean `m` of the period defects. -/
theorem covering_mean_le {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
    π.U.law)))
    (htrack : ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ i : ℤ,
      (⟨s((copyWalk π c x).val.1 i, (copyWalk π c x).val.1 (i + 1)),
          (copyWalk π c x).property.1 i⟩ : Edge) ∈
        stripEdges g n (copyDirection g c) c.shift)
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞)
    (hpath : ∀ᵐ ω ∂P, ∀ (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ),
      cutParameter q i₀ ≤ a → a ≤ b → b ≤ cutParameter q i₁ →
        0 ≤ occurrenceDefect f.h n ω q a b ∧
        occurrenceDefect f.h n ω q a b ≤
          ∑ i ∈ Finset.Ico i₀ i₁,
            occurrenceDefect f.h n ω q (cutParameter q i) (cutParameter q (i + 1)))
    (m : ℝ)
    (hm : ∀ i : ℤ, ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x
    (i + 1))
        ∂(worldLaw P π.U Λ) = m)
    (i₀ i₁ : ℤ) (hi : i₀ ≤ i₁) :
    ∫⁻ x, ⨆ (a : ℝ) (b : ℝ) (_ : copyCut π c x i₀ ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x i₁),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((i₁ - i₀ : ℤ) : ℝ) * m) := by
  have hpath' := (CopyPeriodDefectMeanAux.measurePreserving_world_fst π.U
  Λ).quasiMeasurePreserving.ae hpath
  -- each period defect is nonnegative, almost surely
  have hnn : ∀ i : ℤ, ∀ᵐ x ∂(worldLaw P π.U Λ),
      0 ≤ occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)) :=
      by
    intro i
    filter_upwards [hpath'] with x hx
    have hle : copyCut π c x (i : ℝ) ≤ copyCut π c x ((i : ℝ) + 1) :=
      Roads.monotone_cutParameter (copyWalk π c x) (by linarith only)
    have := (hx (copyWalk π c x) i (i + 1) _ _ le_rfl hle (by push_cast; exact le_rfl)).1
    exact this
  have hmeas : ∀ i : ℤ, AEMeasurable (fun x : World π.U Λ => ENNReal.ofReal
      (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))))
      (worldLaw P π.U Λ) := fun i =>
    (integrable_defect hPF π c R hrule hqin htrack hpot i).aemeasurable.ennreal_ofReal
  have hmm : 0 ≤ m := by
    have := integral_nonneg_of_ae (hnn 0)
    rwa [hm 0] at this
  calc ∫⁻ x, ⨆ (a : ℝ) (b : ℝ) (_ : copyCut π c x i₀ ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x i₁),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b) ∂(worldLaw P π.U Λ)
      ≤ ∫⁻ x, ∑ i ∈ Finset.Ico i₀ i₁, ENNReal.ofReal
          (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)))
          ∂(worldLaw P π.U Λ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpath', ae_all_iff.2 hnn] with x hx hx0
        refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hx0 i]
        exact ENNReal.ofReal_le_ofReal (hx (copyWalk π c x) i₀ i₁ a b hab.1 hab.2.1 hab.2.2).2
    _ = ∑ i ∈ Finset.Ico i₀ i₁, ∫⁻ x, ENNReal.ofReal
          (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1)))
          ∂(worldLaw P π.U Λ) := lintegral_finsetSum' _ fun i _ => hmeas i
    _ = ∑ _i ∈ Finset.Ico i₀ i₁, ENNReal.ofReal m := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_defect_eq hPF π c R hrule hqin htrack hpot i (hnn i), hm i]
    _ = ENNReal.ofReal (((i₁ - i₀ : ℤ) : ℝ) * m) := by
        have hnat : (((i₁ - i₀).toNat : ℕ) : ℝ) = ((i₁ - i₀ : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hi)]
        have hnonneg : (0 : ℝ) ≤ ((i₁ - i₀ : ℤ) : ℝ) := by
          rw [← hnat]
          positivity
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, ENNReal.ofReal_mul hnonneg, ← hnat]
        simp only [ENNReal.ofReal_natCast]

end AhlbergHoffman.Strict.Improvement.CoveringDefectMeanAux
