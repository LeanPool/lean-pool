/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Simultaneous layer-end estimates on the ordinary and modified fields in pl:4680. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Layer-end estimates hold for all the allowed modified fields as well as the ordinary field,
at a common polylogarithmic slack. -/
theorem typA_layerEnds_joint (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Cpl Bpl : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ ∀ D : ℝ, 0 < D →
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (t : ℝ), 2 ≤ k → |t| ≤ 1 →
      ∀ (m : ℕ), 1 ≤ m → m ≤ 2 * k ^ 20 → ∀ d : ℕ,
      let L := k ^ 19
      let n : ℝ := (k : ℝ) ^ 20
      let Ends := LayerEndsAt μ t L (n ^ 4)
        (Cpl * Real.log n ^ Bpl * scaleR μ L t) (Cpl * Real.log n ^ Bpl * scaleW μ L t)
      ∃ G : Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * n ^ (-D)) ∧
        ∀ ω ∈ G, Ends (primaryField ω) ∧ ∀ i < m, ∀ κ : OptionKind, κ.IsExtAdmissible (k ^ 20) →
          Ends (κ.field L t d i (primaryField ω) (auxField ω)) := by
  obtain ⟨Cp, Bp, hCp, hBp, hW⟩ := layerEnds_holdsWOP F hU P hP μ hμ
  refine ⟨Cp, Bp, hCp, hBp, ?_⟩
  intro D hD
  obtain ⟨C, hC, hW⟩ := repair_measurableWitness_of_holdsWOP hW (D + 4) (by linarith)
  refine ⟨48 * C, by positivity, ?_⟩
  intro k t hk ht m hm₀ hm d
  dsimp only
  let q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} := ⟨(k, t), hk, ht.trans (by norm_num)⟩
  obtain ⟨G, hG, htail, hends⟩ := hW q
  let L := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let M (u : ℕ × OptionKind) (ω : RSample) :=
    u.2.field L t d u.1 (primaryField ω) (auxField ω)
  let A (u : ℕ × OptionKind) := M u ⁻¹' G
  have hn : 0 < n := by dsimp [n]; positivity
  have hcard : ((repairOptionIndices (k ^ 20) m).card : ℝ) ≤ 48 * n ^ (4 : ℝ) := by
    simpa only [Real.rpow_ofNat, Nat.cast_pow, n] using
      repair_card_optionIndices (one_le_pow₀ (by omega : 1 ≤ k)) hm
  have htail' : P Gᶜ ≤ ENNReal.ofReal (C * n ^ (-(D + 4))) := by
    simpa only [q, Nat.cast_pow, n] using htail
  obtain ⟨H, hH, hHt, hHA⟩ := repair_measurableWitness_biInter_finset (P := sampleLaw F)
    (E := A) hn hC.le hcard (D := D) (fun u _ => by
      change sampleLaw F (M u ⁻¹' Gᶜ) ≤ _
      rw [(repair_measurePreserving_kindField hP L t d u.1 u.2).measure_preimage
        hG.compl.nullMeasurableSet]
      exact htail')
  refine ⟨H, hH, hHt, fun ω hω => ?_⟩
  have hE (u : ℕ × OptionKind) (hu : u ∈ repairOptionIndices (k ^ 20) m) :=
    hends (hHA ω hω u hu)
  have adapte (u : ℕ × OptionKind) (hu : u ∈ repairOptionIndices (k ^ 20) m) :
      LayerEndsAt μ t L (n ^ 4) (Cp * Real.log n ^ Bp * scaleR μ L t)
        (Cp * Real.log n ^ Bp * scaleW μ L t) (M u ω) := by
    have H := hE u hu
    intro i v hv₁ hv₂ hi₁ hi₂
    have h₁ : i * (k : ℤ) ^ 19 ≤ v.1 := by exact_mod_cast hi₁
    have h₂ : v.1 ≤ (i + 1) * (k : ℤ) ^ 19 := by exact_mod_cast hi₂
    have Hv := H i v (by simpa only [q, Nat.cast_pow, n] using hv₁)
      (by simpa only [q, Nat.cast_pow, n] using hv₂) h₁ h₂
    simp only [q, n, L] at Hv ⊢
    rw [show ((k ^ 19 : ℕ) : ℝ) = (k : ℝ) ^ 19 from Nat.cast_pow k 19]
    exact Hv
  refine ⟨?_, fun i hi κ hκ => adapte (i, κ) (repair_mem_optionIndices hi hκ)⟩
  simpa only [M, repair_ordinaryKind_field] using
    adapte (0, repairOrdinaryKind) (repair_mem_optionIndices hm₀ (repair_ordinaryKind_admissible _))

end FPPCurvature
