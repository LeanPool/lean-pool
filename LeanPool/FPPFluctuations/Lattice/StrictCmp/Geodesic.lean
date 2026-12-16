/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationScale
import LeanPool.FPPFluctuations.Lattice.Classical.Paths

/-! # Uniform exponential bounds for the length and heavy-edge count of geodesics -/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP Set
open scoped NNReal ENNReal

namespace FPPLattice

theorem strictCmp_norm_point_le_l1Dist (z : Vertex 1) : ‖point z‖ ≤ (l1Dist 0 z : ℝ) := by
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist 0 z
  have h := norm_point_sub_le_length p
  rwa [point_zero, zero_sub, norm_neg, hp] at h

private theorem strictCmp_one_le_l1Dist {z : Vertex 1} (hz : z ≠ 0) : 1 ≤ l1Dist 0 z := by
  by_contra! h
  have h' := strictCmp_norm_point_le_l1Dist z
  rw [Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h), Nat.cast_zero, norm_le_zero_iff] at h'
  apply hz
  have h₁ := congrArg (fun t : Pt 1 => t.fst) h'
  have h₂ := congrArg (fun t : Pt 1 => t.snd 0) h'
  change (z.1 : ℝ) = 0 at h₁
  change (z.2 0 : ℝ) = 0 at h₂
  refine Prod.ext (by exact_mod_cast h₁) (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact_mod_cast h₂

private theorem strictCmp_exp_bound {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hdb : d ≤ b)
    {l : ℕ} (hr : 0 ≤ r) (hrl : r ≤ (l : ℝ)) :
    a * Real.exp (-(b * l)) ≤ a * Real.exp (-(d * r)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) ha
  exact (mul_le_mul_of_nonneg_right hdb hr).trans (mul_le_mul_of_nonneg_left hrl hb)

/-- A large geodesic length forces either a costly coordinate path or a cheap long path.
The third event controls the heavy-edge count along every geodesic. -/
theorem exists_geodesic_tail_of_fewHeavy (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) {v : ℝ≥0} {θ c₀ C₀ : ℝ}
    (hθ : 0 ≤ θ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hbound : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (V : Finset (Vertex 1)) (m : ℕ), 1 ≤ m →
        P (fewHeavy v θ V m) ≤ ENNReal.ofReal (C₀ * V.card * Real.exp (-(c₀ * m)))) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ c₀ ∧ 0 < C ∧ C₀ ≤ C ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ z : Vertex 1, z ≠ 0 →
          P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
              walkCost ω γ = passageTime ω 0 z ∧
              (C * ‖point z‖ < γ.length ∨ (heavyCount v ω γ : ℝ) < θ * ‖point z‖)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ‖point z‖))) := by
  obtain ⟨a, k, K, ha, hk, hK, hcheap⟩ := measure_exists_isPath_walkCost_le_mul_length_le F hzero
  obtain ⟨A, b, hA, hb, hcost⟩ := measure_walkCost_gt_le F hexp
  let c := min c₀ (min k b)
  let C := max (max 2 (2 * A / a)) (C₀ + K + A)
  have hc : 0 < c := lt_min hc₀ (lt_min hk hb)
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCsum : C₀ + K + A ≤ C := le_max_right _ _
  have haC : 2 * A ≤ a * C := by
    rw [mul_comm a C, ← div_le_iff₀ ha]
    exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨c, C, hc, min_le_left _ _, by linarith, by linarith, ?_⟩
  intro P _ hP z hz
  let l := l1Dist 0 z
  let r := ‖point z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hrl : r ≤ (l : ℝ) := strictCmp_norm_point_le_l1Dist z
  have hlr : (l : ℝ) ≤ 2 * r := by
    simpa only [l, r, Nat.cast_one, one_add_one_eq_two] using l1Dist_zero_le_norm_point z
  obtain ⟨η, hη, hηl⟩ := exists_isPath_length_eq_l1Dist 0 z
  let H := fewHeavy v θ {0} l
  let D : Set (Config 1) := {ω | A * l < (walkCost ω η : ℝ)}
  let E : Set (Config 1) := {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y),
    γ.IsPath ∧ l ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hsub : {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
      walkCost ω γ = passageTime ω 0 z ∧
      (C * r < γ.length ∨ (heavyCount v ω γ : ℝ) < θ * r)} ⊆ H ∪ (D ∪ E) := by
    rintro ω ⟨γ, hγ, hgeo, hlong | hfew⟩
    · by_cases hD : ω ∈ D
      · exact Or.inr (Or.inl hD)
      have hηD : (walkCost ω η : ℝ) ≤ A * l := le_of_not_gt hD
      have hgeoCost : (walkCost ω γ : ℝ) ≤ (walkCost ω η : ℝ) :=
        NNReal.coe_le_coe.mpr (hgeo ▸ passageTime_le_walkCost ω η)
      have hCr : (l : ℝ) ≤ C * r := hlr.trans (mul_le_mul_of_nonneg_right hC₂ hr)
      have hle : A * (l : ℝ) ≤ a * γ.length := by
        calc
          _ ≤ A * (2 * r) := mul_le_mul_of_nonneg_left hlr hA.le
          _ = (2 * A) * r := by ring
          _ ≤ (a * C) * r := mul_le_mul_of_nonneg_right haC hr
          _ = a * (C * r) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hlong.le ha.le
      exact Or.inr (Or.inr ⟨z, γ, hγ, Nat.cast_le.mp (hCr.trans hlong.le),
        hgeoCost.trans (hηD.trans hle)⟩)
    · have hlen : l ≤ γ.length := l1Dist_le_length γ
      exact Or.inl ⟨0, Finset.mem_singleton_self _, z, γ, hγ, hlen, hfew.trans_le
        (mul_le_mul_of_nonneg_left (hrl.trans (Nat.cast_le.mpr hlen)) hθ)⟩
  have hH : P H ≤ ENNReal.ofReal (C₀ * Real.exp (-(c₀ * l))) := by
    simpa only [H, Finset.card_singleton, Nat.cast_one, mul_one] using
      hbound P hP {0} l (strictCmp_one_le_l1Dist hz)
  have hD : P D ≤ ENNReal.ofReal (A * Real.exp (-(b * l))) := by
    simpa only [D, hηl, add_zero] using hcost P hP η hη.isTrail 0 le_rfl
  have hE : P E ≤ ENNReal.ofReal (K * Real.exp (-(k * l))) := hcheap P hP 0 l
  have hH' := hH.trans (ENNReal.ofReal_le_ofReal (strictCmp_exp_bound (d := c) hC₀.le hc₀.le
    (min_le_left _ _) hr hrl))
  have hD' := hD.trans (ENNReal.ofReal_le_ofReal (strictCmp_exp_bound (d := c) hA.le hb.le
    ((min_le_right c₀ (min k b)).trans (min_le_right k b)) hr hrl))
  have hE' := hE.trans (ENNReal.ofReal_le_ofReal (strictCmp_exp_bound (d := c) hK.le hk.le
    ((min_le_right c₀ (min k b)).trans (min_le_left k b)) hr hrl))
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add le_rfl (measure_union_le _ _)).trans
  refine (add_le_add hH' (add_le_add hD' hE')).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hCsum])
  (Real.exp_nonneg _))

end FPPLattice
