/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.WitnessCutTime
import Mathlib.Tactic.Linarith

/-! Witness bounds at the four row anchors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- Apply the witness estimate at a marked radius to the anchor cuts of both samples. -/
theorem restore_frame_witness_bounds
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem}
    {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hL : 1 ≤ k ^ 19) (hr : 0 < (r : ℝ)) (hspacing : ((k ^ 19 : ℕ) : ℝ) / r ≤ 1)
    (ho : o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (hō : ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k))
    (hm₁ : respLayers (h₀ / 100) k ≤ pr.m) (hm₂ : pr.m < 2 * respLayers (h₀ / 100) k)
    {K₀ : ℝ}
    (hwit : ∀ pr : LayerProblem, respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k
      →
      ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
      ∀ (D₀ ξ ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π →
        ∀ (J : Cls) (c : ℤ), |((c - o.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)| ≤ 3 * r →
        |witY μ t (k ^ 19) (respShift μ k t) pr o r π J c| +
            |witX μ t (k ^ 19) pr o ω π J c| / scaleR μ r t +
            |witZ μ t (k ^ 19) pr o ω π J c| / scaleR μ r t ≤ K₀) :
    (∀ g : Bool, pairSite o ō g ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m) ∧
    (∀ (g : Bool) (J : Cls) (u : ℝ), |u| ≤ 2 →
      let prg := pairProblem pr (refProblem μ t (h₀ / 100) k) g
      let og := pairSite o ō g
      let cut := scaledCut (k ^ 19) r og u
      |witX μ t (k ^ 19) prg og (sampleOf g z) (πw g) J cut| / scaleR μ r t +
      |witZ μ t (k ^ 19) prg og (sampleOf g z) (πw g) J cut| / scaleR μ r t +
      |witY μ t (k ^ 19) (respShift μ k t) prg og r (πw g) J cut| ≤ max 1 K₀) := by
  have hsite (g : Bool) : pairSite o ō g ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m := by cases g <;> assumption
  have hsize (g : Bool) : respLayers (h₀ / 100) k ≤ (pairProblem pr (refProblem μ t (h₀ / 100) k)
    g).m ∧
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m < 2 * respLayers (h₀ / 100) k := by
    cases g
    · exact ⟨hm₁, hm₂⟩
    · refine ⟨le_rfl, ?_⟩
      change respLayers (h₀ / 100) k < 2 * respLayers (h₀ / 100) k
      have hk : 0 < k := by
        by_contra! h
        have hzero : k = 0 := by omega
        simp [hzero] at hL
      have hp : 0 < respLayers (h₀ / 100) k := by
        rw [respLayers, Nat.ceil_pos]
        positivity
      omega
  refine ⟨hsite, ?_⟩
  intro g J u hu prg og cut
  have hc := restore_cut_in_witness_window hL (pairSite o ō g) hr hspacing hu
  have hw := hwit _ (hsize g).1 (hsize g).2 _ (hsite g)
    D₀ ξ ξ' b _ (πw g) (hF.1.1 g) (hF.2.1 g) J _ hc
  change _ ≤ max 1 K₀
  exact (by linarith only [hw] : _ ≤ K₀).trans (le_max_right ..)

end FPPCurvature
