/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Prescribed strip connections and length bounds for the free test. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem pow_norm_le_of_mem_box {x z : Vertex 1} {r : ℕ} (h : z ∈ stripCompareBox x r) :
    ‖point z - point x‖ ≤ 2 * (r : ℝ) := by
  obtain ⟨hl, hr⟩ := pow_mem_box_iff.mp h
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist z x
  have hn := norm_point_sub_le_length p
  rw [hp] at hn
  refine hn.trans ?_
  have h₁ : ((|z.1 - x.1| : ℤ) : ℝ) ≤ r := by exact_mod_cast hl
  have h₂ : ((|z.2 0 - x.2 0| : ℤ) : ℝ) ≤ r := by exact_mod_cast hr
  simp only [l1Dist, Fin.sum_univ_one, Nat.cast_add, Nat.cast_natAbs]
  linarith only [h₁, h₂]

theorem pow_measure_crude_pair_bad (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) :
    ∃ D B c : ℝ, 1 ≤ D ∧ 0 < B ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ {Cs R s : ℝ} {N : ℤ} {p u v : Vertex 1}, 12 ≤ Cs → 1 ≤ R → 1 ≤ s → 2 ≤ N →
        ‖point u - point p‖ ≤ 2 * R → ‖point v - point p‖ ≤ 2 * R →
        InStrip 0 N u → InStrip 0 N v →
        P {ω | ¬ ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 N γ ∧
          (∀ z ∈ γ.support, InTestSquare Cs p R z) ∧
          (γ.length : ℝ) ≤ 2 * (‖point v - point u‖ + 1) ∧
          (walkCost ω γ : ℝ) ≤ D * (‖point v - point u‖ + s)} ≤
            ENNReal.ofReal (B * Real.exp (-(c * s))) := by
  obtain ⟨B, c, hB, hc, hbound⟩ := measure_walkCost_gt_le F hexp
  refine ⟨2 * B + 1, B, c, by linarith, hB, hc, ?_⟩
  intro P _ hP Cs R s N p u v hCs hR hs hN hu hv hus hvs
  obtain ⟨γ, hg, hp, hl⟩ := exists_isStripWalk_isPath_length_le
    (by simpa only [zero_add] using hN) hus hvs
  have hc' : (γ.length : ℝ) ≤ (l1Norm (v - u) : ℝ) + 2 := by exact_mod_cast hl
  have hlen : (γ.length : ℝ) ≤ 2 * (‖point v - point u‖ + 1) := by
    linarith only [hc', stripCompare_l1Norm_le u v]
  have hsquare : (γ.length : ℝ) + 2 * R ≤ Cs * R := by
    linarith only [hlen, hR, locTest_norm_displacement_le hu hv,
      mul_le_mul_of_nonneg_right hCs (by linarith : 0 ≤ R)]
  have hsupp := locTest_support_in_square hu γ hsquare
  refine (measure_mono ?_).trans ((hbound P hP γ hp.isTrail s (by linarith)).trans ?_)
  · intro ω hω
    change B * γ.length + s < (walkCost ω γ : ℝ)
    apply lt_of_not_ge
    intro hcost
    apply hω
    refine ⟨γ, hg, hsupp, hlen, ?_⟩
    nlinarith only [hcost, mul_le_mul_of_nonneg_left hlen hB.le,
      mul_le_mul_of_nonneg_left hs hB.le, norm_nonneg (point v - point u)]
  · apply ENNReal.ofReal_le_ofReal
    gcongr B * Real.exp ?_
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le

theorem pow_geodesic_length_le {μ : PtNorm 1} {a B L s : ℝ} {u v : Vertex 1} {ω : Config 1}
    (ha : 0 < a) (hL : 1 ≤ L) (hLB : B ≤ a * L) (hLs : 1 ≤ a * L) (hs : 0 ≤ s)
    (hμ : μ.val (point v - point u) ≤ B * ‖point v - point u‖)
    (hfree : (passageTime ω u v : ℝ) ≤ μ.val (point v - point u) + s)
    (hcheap : ∀ (w : Vertex 1) (γ : (latticeGraph 1).Walk u w),
      γ.IsPath → s ≤ γ.length → a * γ.length < (walkCost ω γ : ℝ))
    (γ : (latticeGraph 1).Walk u v) (hp : γ.IsPath) (hcost : walkCost ω γ = passageTime ω u v) :
    (γ.length : ℝ) ≤ L * (‖point v - point u‖ + s) := by
  by_cases hl : s ≤ (γ.length : ℝ)
  · have hh := hcheap v γ hp hl
    rw [hcost] at hh
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [hh, hfree, hμ, mul_le_mul_of_nonneg_right hLB (norm_nonneg (point v - point u)),
      mul_le_mul_of_nonneg_right hLs hs]
  · have hd : 0 ≤ ‖point v - point u‖ + s := add_nonneg (norm_nonneg _) hs
    linarith only [lt_of_not_ge hl, norm_nonneg (point v - point u),
      mul_le_mul_of_nonneg_right hL hd]

private theorem pow_shell_dist_ge {p u v : Vertex 1} {r K : ℕ}
    (hu : u ∈ stripCompareBox p r) (hv : v ∉ stripCompareBox p (K * r)) :
    (K - 1 : ℝ) * r ≤ ‖point v - point u‖ := by
  obtain ⟨h₁, h₂⟩ := pow_mem_box_iff.mp hu
  rw [pow_mem_box_iff, not_and_or] at hv
  rcases hv with hv | hv
  · have hnorm := stripCompare_abs_fst_le_norm (point v - point u)
    change |(v.1 : ℝ) - u.1| ≤ _ at hnorm
    have hinner : |(u.1 : ℝ) - p.1| ≤ r := by exact_mod_cast h₁
    have houter : (K : ℝ) * r < |(v.1 : ℝ) - p.1| := by exact_mod_cast lt_of_not_ge hv
    linarith only [hnorm, hinner, houter, abs_sub_le (v.1 : ℝ) u.1 p.1]
  · have hnorm := stripCompare_abs_snd_le_norm (point v - point u)
    change |(v.2 0 : ℝ) - u.2 0| ≤ _ at hnorm
    have hinner : |(u.2 0 : ℝ) - p.2 0| ≤ r := by exact_mod_cast h₂
    have houter : (K : ℝ) * r < |(v.2 0 : ℝ) - p.2 0| := by exact_mod_cast lt_of_not_ge hv
    linarith only [hnorm, hinner, houter, abs_sub_le (v.2 0 : ℝ) (u.2 0) (p.2 0)]

theorem pow_shell_squareTime_ge {p u v : Vertex 1} {r K : ℕ} {a s A : ℝ}
    {N : ℤ} {ω : Config 1}
    (ha : 0 ≤ a) (hs : s ≤ r) (hK : 2 ≤ K) (hAK : A ≤ a * (K - 1))
    (hu : u ∈ stripCompareBox p r) (hv : v ∉ stripCompareBox p (K * r))
    (hcheap : ∀ (w : Vertex 1) (γ : (latticeGraph 1).Walk u w),
      γ.IsPath → s ≤ γ.length → a * γ.length < (walkCost ω γ : ℝ)) :
    ENNReal.ofReal (A * r) ≤ squareTime 1 p (K * r + 1) N false ω u v := by
  refine le_iInf₂ fun γ _ => ?_
  have hdist := pow_shell_dist_ge hu hv
  have hlen := norm_point_sub_le_length γ.bypass
  rw [norm_sub_rev] at hlen
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hslen : s ≤ (γ.bypass.length : ℝ) := by
    nlinarith only [hs, hdist, hlen, mul_le_mul_of_nonneg_right hKR hr]
  have hc := hcheap v γ.bypass γ.bypass_isPath hslen
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have hcost : (walkCost ω γ.bypass : ℝ) ≤ (walkCost ω γ : ℝ) :=
    NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)
  nlinarith only [hcost, hc, mul_le_mul_of_nonneg_left (hdist.trans hlen) ha,
    mul_le_mul_of_nonneg_right hAK hr]

end FPPLattice
