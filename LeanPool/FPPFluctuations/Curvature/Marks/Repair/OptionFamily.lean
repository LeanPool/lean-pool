/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Indices
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Indexed ordinary and modified layer fields used in the simultaneous repair events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem repair_measurePreserving_kindField {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind) :
    MeasurePreserving (fun ω : RSample => κ.field L t d i (primaryField ω) (auxField ω))
      (sampleLaw F) P := by
  cases hcut : κ.cut with
  | none => simpa only [OptionKind.field, hcut] using measurePreserving_primaryField F hP
  | some z =>
    simpa only [OptionKind.field, hcut] using measurePreserving_modLayer_sample F L t d i z hP

/-- The undisplaced ordinary option. -/
@[expose] def repairOrdinaryKind : OptionKind := ⟨none, false, false⟩

theorem repair_ordinaryKind_admissible (n : ℕ) : repairOrdinaryKind.IsExtAdmissible n :=
  Or.inl ⟨rfl, rfl⟩

theorem repair_ordinaryKind_field (L : ℕ) (t : ℝ) (d i : ℕ) (ω aux : Config 1) :
    repairOrdinaryKind.field L t d i ω aux = ω := rfl

theorem repair_optionField_ordinary (L : ℕ) (t : ℝ) (d i : ℕ) (ω aux : Config 1) :
    repairOptionField L t d i repairOrdinaryKind ω aux = ω := by
  have hh (j : ℕ) (Ω : Config 1) : telSuffixField L j 0 Ω = Ω := by
    funext e
    unfold telSuffixField
    rw [show vtx 0 0 = (0 : Vertex 1) from rfl, translate_zero]
    split <;> rfl
  change telSuffixField L (i + 1) 0 (telSuffixField L i 0 ω) = ω
  rw [hh, hh]

/-- At every layer, allow the complete finite set of extended cutoff kinds. -/
@[expose] noncomputable def repairOptionIndices (n m : ℕ) : Finset (ℕ × OptionKind) :=
  Finset.range m ×ˢ repairOptionKinds n

theorem repair_mem_optionIndices {n m i : ℕ} {κ : OptionKind} (hi : i < m)
    (hκ : κ.IsExtAdmissible n) : (i, κ) ∈ repairOptionIndices n m :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, repair_mem_optionKinds hκ⟩

theorem repair_card_optionIndices {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    ((repairOptionIndices n m).card : ℝ) ≤ 48 * (n : ℝ) ^ 4 := by
  have hc : ((repairOptionKinds n).card : ℝ) ≤ 4 * (2 * (n : ℝ) ^ 3 + 4) := by
    exact_mod_cast repair_card_optionKinds n
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₃ : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hc' : ((repairOptionKinds n).card : ℝ) ≤ 24 * (n : ℝ) ^ 3 := by
    linarith only [hc, hn₃]
  rw [repairOptionIndices, Finset.card_product, Finset.card_range, Nat.cast_mul]
  calc
    _ ≤ (2 * (n : ℝ)) * (24 * (n : ℝ) ^ 3) :=
      mul_le_mul hm' hc' (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- Include an integer entrance height in a polynomial window for every layer and kind. -/
theorem repair_card_optionCrossings {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    (((repairOptionIndices n m) ×ˢ repairHeights (3 * n ^ 2)).card : ℝ) ≤ 336 * (n : ℝ) ^ 6 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
  have hh : ((repairHeights (3 * n ^ 2)).card : ℝ) ≤ 7 * (n : ℝ) ^ 2 := by
    rw [repair_card_heights]
    push_cast
    linarith only [h2]
  rw [Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ (48 * (n : ℝ) ^ 4) * (7 * (n : ℝ) ^ 2) :=
      mul_le_mul (repair_card_optionIndices hn hm) hh (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end FPPCurvature
