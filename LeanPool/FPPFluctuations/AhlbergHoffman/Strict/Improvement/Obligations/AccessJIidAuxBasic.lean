/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessFieldIidAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Measurability, finite sums, and finiteness of the tail field -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJIidAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The cells entering the cut correction. -/
def neighbors (K : ℕ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ
    Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3 * (K : ℤ))

/-- The tail field, including the deterministic accounting constant. -/
noncomputable def field (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ)
    (z : ℤ × ℤ) (x : World π.U (Bool × ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (accessField π ap.S ap.rObs z x) + ENNReal.ofReal cS +
    2 * ∑ b ∈ neighbors ap.K z, cutExcess π ap b x

theorem measurable_field (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ) (z : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (field π ap cS z) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  exact ((AccessFieldIidAux.measurable_accessField π ap.S ap.rObs z).ennreal_ofReal.add
    measurable_const).add (measurable_const.mul (Finset.measurable_sum _ fun b _ =>
      CutExcessStationaryAux.measurable_cutExcess π ap b))

/-- Rewrite a centered sum as a sum over fixed offsets. -/
theorem sum_neighbors {M : Type*} [AddCommMonoid M] (K : ℕ) (z : ℤ × ℤ) (G : ℤ × ℤ → M) :
    ∑ b ∈ neighbors K z, G b = ∑ d ∈ neighbors K 0, G (z + d) := by
  classical
  apply Finset.sum_bij (fun b _ => b - z)
  · intro b hb
    simp only [neighbors, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero] at hb ⊢
    omega
  · intro b _ b' _ h
    exact sub_left_injective h
  · intro d hd
    refine ⟨z + d, ?_, by simp only [add_sub_cancel_left]⟩
    simp only [neighbors, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero] at hd ⊢
    omega
  · intro b _
    rw [add_sub_cancel]

/-- A finite mean of every cut control gives simultaneous finiteness of all cut excesses. -/
theorem ae_cutExcess_finite (π : RoadPair P g n) (ap : AccessParams) (C : ℝ)
    (hmean : ∀ b ℓ, ∫⁻ x, cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b ℓ x
      ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ b, cutExcess π ap b x < ⊤ := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hc (b : ℤ × ℤ) (ℓ : Bool × ℤ) : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b ℓ x < ⊤ :=
    ae_lt_top (CutExcessStationaryAux.measurable_cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b ℓ)
      (ne_of_lt (lt_of_le_of_lt (hmean b ℓ) ENNReal.ofReal_lt_top))
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 fun ℓ => hc b ℓ] with x hx b
  have h1 : 1 ∈ candidateIndices ap.m := by
    simp only [candidateIndices, Finset.mem_Icc, le_refl, le_max_right, and_self]
  have hf (face : Face) : (⨅ j ∈ candidateIndices ap.m, candidateControl π ap b face x j) < ⊤ :=
    lt_of_le_of_lt (iInf₂_le 1 h1) (hx b (candidateWall b face 1))
  change (⨆ face : Face, ⨅ j ∈ candidateIndices ap.m, candidateControl π ap b face x j) < ⊤
  have he : (⨆ face : Face, ⨅ j ∈ candidateIndices ap.m, candidateControl π ap b face x j) =
      max (max (⨅ j ∈ candidateIndices ap.m, candidateControl π ap b .plusXi₁ x j)
        (⨅ j ∈ candidateIndices ap.m, candidateControl π ap b .minusXi₁ x j))
      (max (⨅ j ∈ candidateIndices ap.m, candidateControl π ap b .plusXi₂ x j)
        (⨅ j ∈ candidateIndices ap.m, candidateControl π ap b .minusXi₂ x j)) := by
    apply le_antisymm
    · apply iSup_le
      intro face
      cases face <;> simp only [le_max_iff, le_refl, true_or, or_true]
    · exact max_le (max_le (le_iSup (fun face : Face => ⨅ j ∈ candidateIndices ap.m,
      candidateControl π ap b face x j) Face.plusXi₁) (le_iSup (fun face : Face =>
      ⨅ j ∈ candidateIndices ap.m, candidateControl π ap b face x j) Face.minusXi₁))
        (max_le (le_iSup (fun face : Face => ⨅ j ∈ candidateIndices ap.m, candidateControl π ap b
          face x j) Face.plusXi₂) (le_iSup (fun face : Face => ⨅ j ∈ candidateIndices ap.m,
          candidateControl π ap b face x j) Face.minusXi₂))
  rw [he]
  exact max_lt (max_lt (hf _) (hf _)) (max_lt (hf _) (hf _))

theorem field_finite (π : RoadPair P g n) (ap : AccessParams) (cS : ℝ)
    (x : World π.U (Bool × ℤ)) (hx : ∀ b, cutExcess π ap b x < ⊤) (z : ℤ × ℤ) :
    field π ap cS z x < ⊤ := by
  apply ENNReal.add_lt_top.2
  refine ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ?_⟩
  apply ENNReal.mul_lt_top
  · norm_num
  · exact (ENNReal.sum_lt_top).2 fun b _ => hx b

end AhlbergHoffman.Strict.Improvement.AccessJIidAux
