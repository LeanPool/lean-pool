/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.ApRecord.Records

/-!
# Witnesses of failed aperture trials at records

Along regular records the half parameter is eventually at least one, but its
trial bound fails by the definition of the infimum.
-/

public section

namespace FPPLattice

open MeasureTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal

/-- An unbounded tail parameter yields a record sequence (aperture.tex l.323–335: records by
`exists_records`, witnesses of failure at `a(n)/2` by the definition of the infimum). -/
theorem nonempty_apertureRecordSeq (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ)
    (hunb : ¬ BddAbove (apertureA P μ t₀ '' {s | 1 ≤ s})) :
    Nonempty (ApertureRecordSeq P μ t₀) := by
  obtain ⟨C, _, htrial⟩ := exists_apertureA_le F hW
  let a := apertureA P μ t₀
  have hb (s : ℕ) : BddBelow {b | IsApertureAdmissible P μ t₀ s b} :=
    ⟨1, fun _ hb => hb.1⟩
  have ha (s : ℕ) (hs : 1 ≤ s) : IsApertureAdmissible P μ t₀ s (a s) :=
    isApertureAdmissible_apertureA P μ t₀ s hs ⟨_, htrial P hP μ hμ t₀ s hs⟩
  obtain ⟨m, hm, hm1, hm_tendsto, hmreg⟩ := exists_records a C (fun s hs => (ha s hs).1)
    (fun s hs => csInf_le (hb s) (htrial P hP μ hμ t₀ s hs)) hunb
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hm_tendsto.eventually_ge_atTop (2 : ℝ))
  let n (j : ℕ) := m (j + J)
  have hn1 (j : ℕ) : 1 ≤ n j := hm1 (j + J)
  have hfail (j : ℕ) : ∃ y : ℤ, ∃ x : ℝ, |(y : ℝ)| ≤ 2 * (Nat.cast (n j)) ∧ 1 ≤ x ∧
      ENNReal.ofReal (Real.exp (-x)) <
        P {ω | apertureQ t₀ (Nat.cast (n j)) ((y : ℝ) / (Nat.cast (n j))) (a (n j) / 2 * x) <
          |(passageTime ω 0 (vtx (Int.ofNat (n j)) y) : ℝ) - (Nat.cast (n j)) * slopeCost μ ((y : ℝ)
          / (Nat.cast (n j)))|} := by
    have h2 : 2 ≤ a (n j) := hJ (j + J) (by omega)
    have hnot : ¬ IsApertureAdmissible P μ t₀ (n j) (a (n j) / 2) := by
      intro h
      have := csInf_le (hb (n j)) h
      change a (n j) ≤ a (n j) / 2 at this
      linarith only [this, h2]
    by_contra! hnone
    exact hnot ⟨by linarith only [h2], fun y hy x hx => hnone y x hy hx⟩
  choose y x hy hx hxy using hfail
  exact ⟨{
    n := n
    strictMono := fun i j hij => hm (Nat.add_lt_add_right hij J)
    one_le := hn1
    tendsto := hm_tendsto.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j J) tendsto_id)
    reg := fun j s hs => hmreg (j + J) s hs
    y := y
    abs_y_le := hy
    x := x
    one_le_x := hx
    fail := hxy
  }⟩

end FPPLattice
