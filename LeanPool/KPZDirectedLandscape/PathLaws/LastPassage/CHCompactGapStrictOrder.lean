/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Corwin–Hammond Proposition 3.5, equation (6), supplies the compact gap
input used by Proposition 3.6. Lean derives the limiting strict order by
open-set Portmanteau and countable compact exhaustion. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PathLaws.DL

/-- The product measurable space of countably many continuous real paths. -/
local instance instMeasurableSpaceForallNatContinuousMapRealLeanPool :
    MeasurableSpace (ℕ → C(ℝ, ℝ)) := MeasurableSpace.pi

private def compactGapBad (k m : ℕ) (δ : ℝ) : Set (ℕ → C(ℝ, ℝ)) :=
  {f | ∃ i : ℕ, i + 1 < k ∧ ∃ t : Icc (-(m : ℝ)) (m : ℝ),
    f i t.val - f (i + 1) t.val < δ}

private def compactGapCollision (k m : ℕ) : Set (ℕ → C(ℝ, ℝ)) :=
  {f | ∃ i : ℕ, i + 1 < k ∧ ∃ t : Icc (-(m : ℝ)) (m : ℝ),
    f i t.val - f (i + 1) t.val ≤ 0}

private theorem compactGapBad_open (k m : ℕ) (δ : ℝ) :
    IsOpen (compactGapBad k m δ) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨i, hi, t, ht⟩ := hf
  have heval : IsOpen {g : ℕ → C(ℝ, ℝ) |
      g i t.val - g (i + 1) t.val < δ} :=
    isOpen_lt
      (((continuous_eval_const t.val).comp (continuous_apply i)).sub
        ((continuous_eval_const t.val).comp (continuous_apply (i + 1))))
      continuous_const
  filter_upwards [heval.mem_nhds ht] with g hg
  exact ⟨i, hi, t, hg⟩

private theorem compactGapBad_limit_bound
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hP : Tendsto Q atTop (𝓝 P)) (k m : ℕ) (ε δ : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop,
      (Q n : Measure (ℕ → C(ℝ, ℝ))) (compactGapBad k m δ) ≤ ENNReal.ofReal ε) :
    (P : Measure (ℕ → C(ℝ, ℝ))) (compactGapBad k m δ) ≤ ENNReal.ofReal ε := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP
    (compactGapBad_open k m δ)
  have htail := Filter.liminf_le_liminf hbound
  simpa only [Filter.liminf_const] using hlim.trans htail

/-- Corwin–Hammond Proposition 3.5, equation (6), is the compact gap input used
by Proposition 3.6. This Lean derivation transfers it by open-set Portmanteau
and uses countable compact exhaustion for the final simultaneous all-time
strict-order step. -/
theorem ae_strictAnti_rows_of_compact_min_gap
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hP : Tendsto Q atTop (𝓝 P))
    (hgap : ∀ (k m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
        (Q n : Measure (ℕ → C(ℝ, ℝ)))
          {f | ∃ i : ℕ, i + 1 < k ∧
            ∃ t : Icc (-(m : ℝ)) (m : ℝ),
              f i t.val - f (i + 1) t.val < δ} ≤ ENNReal.ofReal ε) :
    ∀ᵐ f ∂(P : Measure (ℕ → C(ℝ, ℝ))), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => f i t) := by
  classical
  have hcollision (k m : ℕ) :
      (P : Measure (ℕ → C(ℝ, ℝ))) (compactGapCollision k m) = 0 := by
    apply le_antisymm
    · -- Every compact collision lies in each open bad-gap event.
      have hle (ε : ℝ) (hε : 0 < ε) :
          (P : Measure (ℕ → C(ℝ, ℝ))) (compactGapCollision k m) ≤ ENNReal.ofReal ε := by
        obtain ⟨δ, hδ, htail⟩ := hgap k m ε hε
        have hlim := compactGapBad_limit_bound Q P hP k m ε δ htail
        have hsubset : compactGapCollision k m ⊆ compactGapBad k m δ := by
          intro f hf
          obtain ⟨i, hi, t, ht⟩ := hf
          exact ⟨i, hi, t, lt_of_le_of_lt ht hδ⟩
        exact (measure_mono hsubset).trans hlim
      -- Arbitrarily small real bounds force an ENNReal measure to vanish.
      refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε htop
      have hεreal : 0 < ε.toReal := by exact_mod_cast hε
      have hsmall := hle (ε.toReal / 2) (by linarith)
      have hsmall' : ENNReal.ofReal (ε.toReal / 2) ≤ ε := by
        rw [← ENNReal.ofReal_toReal (by simp : (ε : ℝ≥0∞) ≠ ⊤)]
        exact ENNReal.ofReal_le_ofReal (half_le_self (le_of_lt hεreal))
      simpa [zero_add] using hsmall.trans hsmall'
    · exact bot_le
  -- Intersect the null collision complements over ranks and integer radii.
  have hclean : ∀ᵐ f ∂(P : Measure (ℕ → C(ℝ, ℝ))),
      ∀ k m : ℕ, f ∉ compactGapCollision k m := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro m
    exact measure_eq_zero_iff_ae_notMem.mp (hcollision k m)
  filter_upwards [hclean] with f hf
  intro t
  refine strictAnti_nat_of_succ_lt fun i => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  have ht : t ∈ Icc (-(m : ℝ)) (m : ℝ) :=
    abs_le.mp (le_of_lt hm)
  have hnot := hf (i + 2) m
  have hlt : ¬ f i t - f (i + 1) t ≤ 0 := by
    intro hle
    apply hnot
    exact ⟨i, by omega, ⟨t, ht⟩, hle⟩
  linarith

end PathLaws.DL
