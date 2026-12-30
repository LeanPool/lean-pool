/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClock
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRulePeriodAuxBasic

/-!
# The period cost and the period excess of the concatenated rule

Source: Part V, Definition 3.2 and Section 3.3. By `concatRule_clock` the first cut at integer level
`j` is the start
`S (j m)` of patch `j m` (the clock is `j` there). The period between the cuts at `i` and `i + 1`
therefore consists of
the occurrences `[S (i m), S ((i + 1) m))`, which are the blocks `[S j, S (j + 1))` of the patches
`j ∈ [i m, (i + 1) m)`; each block pays the cost of its patch in `ω ∘ edgeShift (j z)`. The walk
points at the two
cuts are `i m z` and `(i + 1) m z`, whose difference is `m z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRulePeriodAux

open AhlbergHoffman.Strict

/-- The walk point at the label of a block start is the block's translation vector. -/
theorem walkPoint_label (p : ParametrizedWalk) (S : ℤ → ℤ) (k : ℤ) (v : ℤ × ℤ)
    (hv : p.val.1 (S k) = v) : walkPoint p (S k : ℝ) = toPlane v := by
  unfold walkPoint
  simp [hv]

/-- The lattice displacement between the walk points at the starts of patches `a` and `b` is `(b -
a) • z`.
-/
theorem toPlane_label_sub (a b : ℤ) (m : ℕ) (hb : b = a + m) (z : ℤ × ℤ) :
    toPlane (b • z) - toPlane (a • z) = (m : ℝ) • toPlane z := by
  subst hb
  ext i
  fin_cases i <;> simp [toPlane] <;> ring

/-- The period cost and the period excess of the concatenated rule are the sums of the `m` patch
costs (and the
tilted displacement `m z`). -/
theorem period_main (n : ℕ+) (h : Plane →L[ℝ] ℝ)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m))
    (ω : Config) (i : ℤ) :
    roadPeriodCost ω (rule ω) i =
        ∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ) ∧
      periodExcess h n ω (rule ω) i =
        (∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ))
          -
          tilt n * h ((m : ℝ) • toPlane z) := by
  obtain ⟨S, hS0, hSL, hv, hc⟩ := hrule ω
  obtain ⟨hsm, hcl⟩ := concatRule_clock m hm z hz γ rule hrule ω
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : ∀ k : ℤ, 1 ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length := fun k =>
    ConcatRuleClockAux.one_le_length hz _
  have hSmono : Monotone S := monotone_int_of_le_succ fun k => by
    have := hL k
    rw [hSL k]
    omega
  -- the first cut at integer level `j` is the start of patch `j m`
  have hcut : ∀ j : ℤ, cutParameter (rule ω) (j : ℝ) = (S (j * m) : ℝ) := by
    intro j
    have h1 : (rule ω).val.2 (S (j * m) : ℝ) = j := by
      have := hc (j * m) (S (j * m)) le_rfl (by
        have := hSL (j * m)
        have := hL (j * m)
        have h2 : S (j * m) ≤ S (j * m + 1) := hSmono (by omega)
        exact_mod_cast h2)
      rw [this]
      push_cast
      field_simp
      simp
    exact hsm.injective ((hcl j).1.trans h1.symm)
  have hcut1 : ∀ j : ℤ, cutParameter (rule ω) ((j : ℝ) + 1) = (S ((j + 1) * m) : ℝ) := by
    intro j
    have := hcut (j + 1)
    push_cast at this
    exact this
  have hab : S (i * m) ≤ S ((i + 1) * m) := hSmono (by nlinarith [(Int.natCast_nonneg m)])
  have hio : i * (m : ℤ) ≤ (i + 1) * m := by nlinarith [(Int.natCast_nonneg m)]
  -- the sum of the weights of the period occurrences
  have hsum : ∑ k ∈ Finset.Ico (S (i * m)) (S ((i + 1) * m)),
      (ω ⟨s((rule ω).val.1 k, (rule ω).val.1 (k + 1)), (rule ω).property.1 k⟩ : ℝ) =
        ∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)
          := by
    rw [sum_Ico_label hSmono _ hio]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSL j]
    exact patch_cost_eq ω (rule ω) (j • z) (γ (ω ∘ Bridge.edgeShift (j • z))) (S j) (hv j)
  constructor
  · rw [Roads.roadPeriodCost_eq_occurrenceCost ω (rule ω) i (S (i * m)) (S ((i + 1) * m))
      (hcut i) (hcut1 i) hab]
    exact hsum
  · unfold periodExcess forwardExcess fractionalOccurrenceCost
    rw [hcut i, hcut1 i, Int.floor_intCast, Int.ceil_intCast,
      Roads.sum_overlap_int _ hab, hsum]
    have hp : ∀ k : ℤ, walkPoint (rule ω) (S k : ℝ) = toPlane (k • z) := fun k =>
      walkPoint_label (rule ω) S k _ (by simpa using hv k 0 (Nat.zero_le _))
    rw [hp, hp, toPlane_label_sub (i * m) ((i + 1) * m) m (by ring) z]

end AhlbergHoffman.Strict.Improvement.ConcatRulePeriodAux
