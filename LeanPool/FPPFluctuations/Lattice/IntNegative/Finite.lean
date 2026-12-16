/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Data.Finset.Image
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compactness of the cheap-duration tests in the proof of the intrinsic negative deviation. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- A finite family of positive rational durations tests all sufficiently large lengths. -/
theorem int_exists_finite_cheap_durations_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_cheap_subseq_of_envelope_le :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)),
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
          ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hcompare : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t) :
    ∃ H : Finset ℚ, H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∃ h ∈ H, ENNReal.ofReal η ≤ P (intCheapEvent μ n t h η) := by
  classical
  by_contra hnone
  let H (j : ℕ) : Finset ℚ :=
    insert 1 (((Finset.range (j + 1)).image (fun i => (Encodable.decode (α := ℚ) i).getD 1)).filter
      (0 < ·))
  let ε (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hb (j : ℕ) : ∃ t : ℝ, |t| ≤ 1 ∧ ∃ n : ℕ, j + 1 ≤ n ∧
      ∀ h ∈ H j, ¬ ENNReal.ofReal (ε j) ≤ P (intCheapEvent μ n t h (ε j)) := by
    have hpos : ∀ h ∈ H j, 0 < h := by
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact zero_lt_one
      · exact (Finset.mem_filter.mp hh).2
    have hε : 0 < ε j := by dsimp [ε]; positivity
    have hfail : ¬ (∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, j + 1 ≤ n →
        ∃ h ∈ H j, ENNReal.ofReal (ε j) ≤ P (intCheapEvent μ n t h (ε j))) :=
      fun hall => hnone ⟨H j, ⟨1, Finset.mem_insert_self _ _⟩, hpos,
        ε j, hε, j + 1, Nat.succ_pos j, hall⟩
    push Not at hfail ⊢
    exact hfail
  choose t ht n hn hbad using hb
  obtain ⟨C, _, hC⟩ := hcompare
  have hn' (j : ℕ) : 1 ≤ (n j : ℝ) := by exact_mod_cast (show 1 ≤ n j from (Nat.succ_le_succ
    (Nat.zero_le j)).trans (hn j))
  have hR (j : ℕ) : 0 < scaleR μ (n j) (t j) :=
    (scaleR_spec μ (zero_lt_one.trans_le (hn' j)) (t j)).1
  obtain ⟨φ, hφ, h, hh, η, hη, hcheap⟩ := h_int_cheap_subseq_of_envelope_le F hexp hatom
    P hP μ hμ (max 1 C) (le_max_left ..) n t
    (tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hn j)) tendsto_id) ht
    (Eventually.of_forall fun j => (hC (t j) (ht j) (n j) (hn' j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hR j).le))
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hsmall : ∀ᶠ j in atTop, ε (φ j) < η :=
    (hεlim.comp hφ.tendsto_atTop).eventually_lt_const hη
  have hmem : ∀ᶠ j in atTop, h ∈ H (φ j) := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (Encodable.encode h)] with j hj
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨Encodable.encode h, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        by simp only [Encodable.encodek, Option.getD_some]⟩, hh⟩
  obtain ⟨j, hjcheap, hjsmall, hjmem⟩ := (hcheap.and (hsmall.and hmem)).exists
  apply hbad (φ j) h hjmem
  refine (ENNReal.ofReal_le_ofReal hjsmall.le).trans (hjcheap.trans (measure_mono ?_))
  intro ω hω
  exact hω.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hjsmall.le (hR (φ j)).le) _)

end FPPLattice
