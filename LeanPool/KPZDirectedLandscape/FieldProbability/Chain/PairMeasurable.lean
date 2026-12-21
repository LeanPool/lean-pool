/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.EdgeMoment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Finset.Preimage

/-! Measurability and finite exhaustion of the normalized pair supremum. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open MeasureTheory
open scoped ENNReal NNReal

/-- One normalized increment moment. The pair supremum uses it only off the diagonal. -/
@[expose] noncomputable def fieldPairMoment {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) (x y : S) (ω : Ω) : ℝ≥0∞ :=
  (↑(nndist (U x ω) (U y ω) ^ p / nndist x y ^ b : ℝ≥0) : ℝ≥0∞)

theorem fieldPairMoment_eq_ofReal {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) (x y : S) (ω : Ω) :
    fieldPairMoment U p b x y ω =
      ENNReal.ofReal (dist (U x ω) (U y ω) ^ p / dist x y ^ b) := by
  rw [fieldPairMoment, ← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_div, NNReal.coe_rpow, dist_nndist]

theorem measurable_fieldPairMoment {S Ω : Type*} [MetricSpace S] [MeasurableSpace Ω]
    {U : S → Ω → ℝ} (hU : ∀ x, Measurable (U x)) {p : ℝ} (hp : 0 ≤ p) (b : ℝ) (x y : S) :
    Measurable (fieldPairMoment U p b x y) := by
  change Measurable (fun ω => (↑(nndist (U x ω) (U y ω) ^ p / nndist x y ^ b : ℝ≥0) : ℝ≥0∞))
  simp only [div_eq_mul_inv, ENNReal.coe_mul]
  exact (measurable_fieldMomentPower ((hU x).nndist (hU y)) hp).mul measurable_const

/-- The supremum over distinct pairs, with value zero when there are no such pairs. -/
@[expose] noncomputable def fieldPairSup {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (x : S) (y : S) (_ : x ≠ y), fieldPairMoment U p b x y ω

theorem measurable_fieldPairSup {S Ω : Type*} [MetricSpace S] [Countable S] [MeasurableSpace Ω]
    {U : S → Ω → ℝ} (hU : ∀ x, Measurable (U x)) {p : ℝ} (hp : 0 ≤ p) (b : ℝ) :
    Measurable (fieldPairSup U p b) :=
  Measurable.iSup fun x => Measurable.iSup fun y => Measurable.iSup fun _ : x ≠ y =>
    measurable_fieldPairMoment hU hp b x y

/-- Pull back the finite ranges of natural numbers along a countable enumeration. -/
theorem exists_fieldFinsetExhaustion (S : Type*) [Countable S] :
    ∃ s : ℕ → Finset S, Monotone s ∧ ∀ x : S, ∃ n, x ∈ s n := by
  obtain ⟨inst⟩ := nonempty_encodable S
  let _ : Encodable S := inst
  let s (n : ℕ) : Finset S :=
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  refine ⟨s, ?_, ?_⟩
  · intro m n hmn x hx
    have hm := Finset.mem_range.mp (Finset.mem_preimage.mp hx)
    exact Finset.mem_preimage.mpr (Finset.mem_range.mpr (hm.trans_le hmn))
  · intro x
    exact ⟨Encodable.encode x + 1,
      Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩

end KPZDirectedLandscape.FieldProbability
