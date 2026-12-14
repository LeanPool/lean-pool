/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Partition
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! The priced comparison budget for the five complementary pieces of a four-row crossing. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_row_kernel_parts (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    kernelCost μ t ω p =
      kernelCost μ t ω (p.take a) + segmentReduced μ t ω p a b + segmentReduced μ t ω p b c +
        segmentReduced μ t ω p c d + kernelCost μ t ω (p.drop d) := by
  rw [sep_kernelCost_eq_reducedCost μ t ω p htangent,
    compact_reducedCost_split μ t ω p (hab.trans (hbc.trans hcd)),
    hit_segmentReduced_add μ t ω p hab (hbc.trans hcd),
    hit_segmentReduced_add μ t ω p hbc hcd,
    ← sep_kernelCost_eq_reducedCost μ t ω (p.take a) htangent,
    ← sep_kernelCost_eq_reducedCost μ t ω (p.drop d) htangent]
  ring

/-- Removing the row segments from the prefix and suffix leaves the outside pieces, the two
gaps across time ±1, and the central piece. The middle layer uses the option field. -/
theorem hit_option_row_budget (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) {i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ) (hy : W.y₀ ∈ pr.grp J)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₀ : a₀ ≤ b₀) (h₁ : b₀ ≤ a₁) (h₂ : a₁ ≤ b₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ a₃) (h₅ : a₃ ≤ b₃) :
    let mid := κ.field L t d i ω aux
    let row₀ := segmentReduced μ t ω W.pre a₀ b₀
    let row₁ := segmentReduced μ t ω W.pre a₁ b₁
    let row₂ := segmentReduced μ t ω W.post a₂ b₂
    let row₃ := segmentReduced μ t ω W.post a₃ b₃
    let gap₀ := segmentReduced μ t ω W.pre b₀ a₁
    let core := kernelCost μ t ω (W.pre.drop b₁) + kernelCost μ t mid W.mid +
      kernelCost μ t ω (W.post.take a₂)
    let gap₃ := segmentReduced μ t ω W.post b₂ a₃
    optionValue μ t L d pr J ω aux W =
      ((optPrefix μ t L d pr J ω W a₀ + gap₀ + core + gap₃ + optSuffix μ t L d pr ω W b₃ +
        (row₀ + row₁ + row₂ + row₃) : ℝ) : EReal) := by
  dsimp only
  rw [optionValue, arrival]
  simp only [ite_eq_left hy, ← EReal.coe_add, EReal.coe_eq_coe_iff, optPrefix, optSuffix]
  rw [hit_row_kernel_parts μ t ω htangent W.pre h₀ h₁ h₂,
    hit_row_kernel_parts μ t ω htangent W.post h₃ h₄ h₅]
  ring

/-- Once a comparison walk has four visiting segments, any one internal piece has bounded cost
when the other four complementary pieces have bounded floors. All row gains cancel. -/
theorem hit_gap_upper_of_row_budget {Q M gain₀ gain₁ gain₂ gain₃ A E : ℝ}
    {row₀ row₁ row₂ row₃ outerPre outerPost gap₀ gap₁ gap₂ : ℝ}
    (hr₀ : (-gain₀ - A) * Q ≤ row₀) (hr₁ : (-gain₁ - A) * Q ≤ row₁)
    (hr₂ : (-gain₂ - A) * Q ≤ row₂) (hr₃ : (-gain₃ - A) * Q ≤ row₃)
    (hpre : -E * Q ≤ outerPre - M) (hpost : -E * Q ≤ outerPost)
    (hg₀ : -E * Q ≤ gap₀) (hg₁ : -E * Q ≤ gap₁) (hg₂ : -E * Q ≤ gap₂)
    (hbudget : outerPre + gap₀ + gap₁ + gap₂ + outerPost + (row₀ + row₁ + row₂ + row₃) ≤
      M + (-(gain₀ + gain₁ + gain₂ + gain₃) + 1) * Q) :
    gap₀ ≤ (1 + 4 * A + 4 * E) * Q ∧ gap₁ ≤ (1 + 4 * A + 4 * E) * Q ∧
      gap₂ ≤ (1 + 4 * A + 4 * E) * Q := by
  simp only [sub_mul, add_mul, neg_mul, one_mul] at hr₀ hr₁ hr₂ hr₃ hbudget ⊢
  ring_nf at hpre hpost hg₀ hg₁ hg₂ ⊢
  have h := hbudget
  ring_nf at h hr₀ hr₁ hr₂ hr₃
  constructor
  · linarith only [h, hr₀, hr₁, hr₂, hr₃, hpre, hpost, hg₁, hg₂]
  · constructor
    · linarith only [h, hr₀, hr₁, hr₂, hr₃, hpre, hpost, hg₀, hg₂]
    · linarith only [h, hr₀, hr₁, hr₂, hr₃, hpre, hpost, hg₀, hg₁]

end FPPCurvature
