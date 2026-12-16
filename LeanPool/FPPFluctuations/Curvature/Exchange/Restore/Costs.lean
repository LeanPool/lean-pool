/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Priced cost balances for comparing an option with the restored ordinary walk (pl:4854–4863). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped BigOperators

private theorem restore_kernelCost_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) {a b : ℕ} (hab : a ≤ b)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    kernelCost μ t ω p =
      kernelCost μ t ω (p.take a) + segmentReduced μ t ω p a b +
        kernelCost μ t ω (p.drop b) := by
  simpa only [sep_kernelCost_eq_reducedCost _ _ _ _ htangent] using
    compact_reducedCost_split μ t ω p hab

private theorem restore_kernelCost_take_add_segment (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) {a b : ℕ} (hab : a ≤ b)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    kernelCost μ t ω (p.take b) =
      kernelCost μ t ω (p.take a) + segmentReduced μ t ω p a b := by
  have h := restore_kernelCost_split μ t ω p hab htangent
  have h' := sep_kernelCost_append μ t ω (p.take b) (p.drop b)
  rw [Walk.append_take_drop_eq] at h'
  linarith only [h, h']

private theorem restore_kernelCost_segment_add_drop (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) {a b : ℕ} (hab : a ≤ b)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    kernelCost μ t ω (p.drop a) =
      segmentReduced μ t ω p a b + kernelCost μ t ω (p.drop b) := by
  have h := restore_kernelCost_split μ t ω p hab htangent
  have h' := sep_kernelCost_append μ t ω (p.take a) (p.drop a)
  rw [Walk.append_take_drop_eq] at h'
  linarith only [h, h']

/-- The value of an admissibly priced option is the sum of its exterior prices, row segments,
joining segments and core. The core retains the option's field in the middle layer. -/
theorem restore_optionValue_eq_sum {L d : ℕ} {pr : LayerProblem} {i : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t : ℝ) (J : Cls) (ω aux : Config 1) (W : OptionWalk L d pr.m i κ)
    (hstart : W.y₀ ∈ pr.grp J)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₀ : a₀ ≤ b₀) (h₀₁ : b₀ ≤ a₁) (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂) (h₂₃ : b₂ ≤ a₃) (h₃ : a₃ ≤ b₃) :
    optionValue μ t L d pr J ω aux W =
      ((optPrefix μ t L d pr J ω W a₀ + optSuffix μ t L d pr ω W b₃ +
        (segmentReduced μ t ω W.pre a₀ b₀ + segmentReduced μ t ω W.pre a₁ b₁ +
          segmentReduced μ t ω W.post a₂ b₂ + segmentReduced μ t ω W.post a₃ b₃) +
        (segmentReduced μ t ω W.pre b₀ a₁ + segmentReduced μ t ω W.post b₂ a₃) +
        (kernelCost μ t ω (W.pre.drop b₁) + kernelCost μ t (κ.field L t d i ω aux) W.mid +
          kernelCost μ t ω (W.post.take a₂)) : ℝ) : EReal) := by
  simp only [optionValue, arrival, ite_eq_left hstart, ← EReal.coe_add,
    optPrefix, optSuffix]
  apply congrArg ((↑) : ℝ → EReal)
  rw [restore_kernelCost_split μ t ω W.pre h₀₁ htangent,
    restore_kernelCost_split μ t ω W.post h₂₃ htangent,
    restore_kernelCost_take_add_segment μ t ω W.pre h₀ htangent,
    restore_kernelCost_take_add_segment μ t ω W.post h₂ htangent,
    restore_kernelCost_segment_add_drop μ t ω W.pre h₁ htangent,
    restore_kernelCost_segment_add_drop μ t ω W.post h₃ htangent]
  ring

/-- Cancel the exterior offsets of the four row floors against the priced exterior bounds. -/
theorem restore_frame_option_lower
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z : PairSample} {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)}
    {e f : Bool} (ω aux : Config 1) (J : Cls) {κ : OptionKind}
    (W : OptionWalk (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m
      (pairSite o ō e).1 κ)
    {l : Fin 2} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hd : IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f ω W l
      a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (hQ : 0 < scaleR μ r t) (penalty outerErr joinErr : ℝ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let Me := (levelMin μ t L pe J (primaryField (sampleOf e z))).toReal
    let c₀ := witC0 μ t L pe oe (sampleOf e z) (πw e)
    let Q := scaleR μ r t
    W.y₀ ∈ pe.grp J →
    witX μ t L pe oe (sampleOf e z) (πw e) (clsOf l) (scaledCut L r oe (-2)) +
      penalty - outerErr ≤ optPrefix μ t L d pe J ω W a₀ - (Me - c₀) →
    witZ μ t L pe oe (sampleOf e z) (πw e) .A (scaledCut L r oe 2) -
      outerErr ≤ optSuffix μ t L d pe ω W b₃ - c₀ →
    -joinErr ≤ segmentReduced μ t ω W.pre b₀ a₁ + segmentReduced μ t ω W.post b₂ a₃ →
    (((Me + penalty -
      ((∑ j, S j) * Q + (2 * outerErr + 4 * εv * Q + joinErr)) +
      witX μ t L pf of (sampleOf f z) (πw f) (clsOf l) (scaledCut L r of (-1 / 2)) +
      witZ μ t L pf of (sampleOf f z) (πw f) .A (scaledCut L r of (1 / 2)) +
      (kernelCost μ t ω (W.pre.drop b₁) + kernelCost μ t (κ.field L t d oe.1 ω aux) W.mid +
        kernelCost μ t ω (W.post.take a₂)) : ℝ) : EReal)) ≤
      optionValue μ t L d pe J ω aux W := by
  dsimp only
  intro hstart hpre hpost hjoins
  rcases hd with ⟨h₀₁, h₂₃, h₀row, h₁row, h₂row, h₃row⟩
  rcases h₀row with ⟨ha₀, _, _, _, _, _, _, _, _, _, _, _, hc₀⟩
  rcases h₁row with ⟨ha₁, _, _, _, _, _, _, _, _, _, _, _, hc₁⟩
  rcases h₂row with ⟨ha₂, _, _, _, _, _, _, _, _, _, _, _, hc₂⟩
  rcases h₃row with ⟨ha₃, _, _, _, _, _, _, _, _, _, _, _, hc₃⟩
  rw [restore_optionValue_eq_sum μ t J ω aux W hstart htangent
    ha₀.le h₀₁ ha₁.le ha₂.le h₂₃ ha₃.le, EReal.coe_le_coe_iff, Fin.sum_univ_four]
  simp only [add_mul, sub_mul, neg_mul, div_mul_cancel₀ _ hQ.ne'] at hc₀ hc₁ hc₂ hc₃
  linarith only [hc₀, hc₁, hc₂, hc₃, hpre, hpost, hjoins]

end FPPCurvature
