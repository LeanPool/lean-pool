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
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.IdentDistrib
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Signed coordinate swap and rounding

The steep chart uses the absolute rounded height as its length and divides
the original length by that height to recover the swapped endpoint exactly.
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private def swapSign (k : ℤ) : ℤ := if 0 ≤ k then 1 else -1

private theorem swapSign_cases (k : ℤ) : swapSign k = 1 ∨ swapSign k = -1 := by
  by_cases hk : 0 ≤ k
  · exact Or.inl (ite_eq_left hk)
  · exact Or.inr (ite_eq_right hk)

private theorem swapSign_mul (k : ℤ) : swapSign k * k = |k| := by
  by_cases hk : 0 ≤ k
  · rw [swapSign, ite_eq_left hk, one_mul, abs_of_nonneg hk]
  · rw [swapSign, ite_eq_right hk, neg_one_mul, abs_of_nonpos (le_of_not_ge hk)]

/-- Interchanging and reflecting axes (pl:2237): the two passage times have the same law. -/
theorem passageTime_vtx_swap_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (a b : ℤ) :
    IdentDistrib (fun ω => (passageTime ω 0 (vtx a b) : ℝ))
      (fun ω => (passageTime ω 0 (vtx |b| |a|) : ℝ)) P P := by
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none (some 0)
  let ε : Option (Fin 1) → ℤ := fun i => i.elim (swapSign b) (fun _ => swapSign a)
  have he (i : Option (Fin 1)) : ε i = 1 ∨ ε i = -1 := by
    cases i
    · exact swapSign_cases b
    · exact swapSign_cases a
  let Φ := signedPermIso (σ := σ) he
  have hzero : Φ 0 = 0 := signedPerm_zero σ ε
  have hv : Φ (vtx a b) = vtx |b| |a| := by
    apply vertexCoord_injective
    funext i
    change vertexCoord (signedPerm σ ε (vtx a b)) i = _
    rw [vertexCoord_signedPerm]
    dsimp only
    cases i with
    | none =>
      rw [show σ none = some 0 from Equiv.swap_apply_left _ _]
      exact swapSign_mul b
    | some i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [show σ (some 0) = none from Equiv.swap_apply_right _ _]
      exact swapSign_mul a
  have hmp := IsIIDWeights.measurePreserving_transport hP Φ
  have hlaw : IdentDistrib (transport Φ) id P P :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, hmp.map_eq.trans Measure.map_id.symm⟩
  have h := hlaw.comp (measurable_passageTime 0 (vtx a b))
  have hcomp : (fun ω => passageTime ω 0 (vtx a b)) ∘ transport Φ =
      fun ω => passageTime ω 0 (vtx |b| |a|) := by
    funext ω
    rw [Function.comp_apply, passageTime_transport, hzero, hv]
  rw [hcomp, Function.comp_id] at h
  exact h.symm.comp measurable_coe_nnreal_real

/-- The swapped length differs from `n * |t|` by at most half a lattice spacing. -/
theorem swap_rounding_length {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) :
    let m := (round ((n : ℝ) * t)).natAbs
    n ≤ m ∧ |(m : ℝ) - n * (|t|)| ≤ 1 / 2 := by
  dsimp only
  let m := (round ((n : ℝ) * t)).natAbs
  have herr : |(m : ℝ) - n * (|t|)| ≤ 1 / 2 := by
    rw [show m = (round ((n : ℝ) * t)).natAbs from rfl, scPair_cast_natAbs]
    rw [show (n : ℝ) * |t| = |(n : ℝ) * t| by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (abs_sub_round _))
  have hlo : (n : ℝ) ≤ (n : ℝ) * |t| := le_mul_of_one_le_right (by positivity) ht.le
  have h : (n : ℝ) < (m : ℝ) + 1 := by linarith only [hlo, (abs_le.mp herr).1]
  have h' : n < m + 1 := by exact_mod_cast h
  exact ⟨by omega, herr⟩

/-- The swapped chart is in the unit chart and its passage time has the original law. -/
theorem swap_unit_chart (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {t : ℝ} (ht : 1 < |t|) {n : ℕ} (hn : 1 ≤ n) :
    let m := (round ((n : ℝ) * t)).natAbs
    n ≤ m ∧ |(n : ℝ) / m| ≤ 1 ∧ round ((m : ℝ) * ((n : ℝ) / m)) = (n : ℤ) ∧
      IdentDistrib
        (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ))
        (fun ω => (passageTime ω 0 (vtx m (round ((m : ℝ) * ((n : ℝ) / m)))) : ℝ)) P P := by
  dsimp only
  let m := (round ((n : ℝ) * t)).natAbs
  have hnm : n ≤ m := (swap_rounding_length hn ht).1
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hn) hnm
  have hround : round ((m : ℝ) * ((n : ℝ) / m)) = (n : ℤ) := by
    rw [mul_div_cancel₀ _ hm.ne', ← Int.cast_natCast, round_intCast]
  refine ⟨hnm, ?_, hround, ?_⟩
  · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le)]
    exact div_le_one_of_le₀ hnmR hm.le
  · rw [hround]
    simpa only [← Int.natCast_natAbs, Int.natAbs_natCast] using
      passageTime_vtx_swap_identDistrib F P hP n (round ((n : ℝ) * t))

end FPPCurvature
