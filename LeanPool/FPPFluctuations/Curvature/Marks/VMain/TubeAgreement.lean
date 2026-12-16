/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Choice
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Transfer
import Mathlib.Tactic.Linarith

/-! Agreement of the channel choices in environments sharing the tube edges (pl:4504). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem tube_walk_dart_mem_region {T : TubeSetup} (h : T.Fits)
    (hcut : T.cut T.K = T.i₀ + T.ℓ) {n : ℕ} (hn : n ≤ T.K)
    {p : (latticeGraph 1).Walk (T.anchor 0) (T.anchor n)}
    (hp : IsLayeredWalk T.L (T.cut 0) (T.cut n) p)
    (ht : ∀ z ∈ p.support, T.inTube z) {d : (latticeGraph 1).Dart} (hd : d ∈ p.darts) :
    tubesDartEdge d ∈ channelRegion T.μ T.t T.r T.L T.i₀ T.ℓ T.y₀ T.D := by
  obtain ⟨hne, hlo, hhi⟩ := hp.1 d hd
  refine ⟨⟨hne, T.tubes_start_cut ▸ hlo, hhi.trans_le (hcut ▸ T.tubes_cut_mono hn)⟩, ?_⟩
  have ha := T.tubes_anchor_col h 0
  have hL : 0 ≤ (T.L : ℤ) := by positivity
  have hcol : T.cut 0 * T.L ≤ (T.anchor 0).1 ∧ (T.anchor 0).1 ≤ T.cut n * T.L :=
    ⟨ha.ge, ha ▸ mul_le_mul_of_nonneg_right (T.tubes_cut_mono (Nat.zero_le n)) hL⟩
  have hmotion (z) (hz : z ∈ p.support) :
      |lineOffset T.t 0 (z - cutSite T.L T.i₀ T.y₀)| ≤ (T.D + 1) * T.W := by
    obtain ⟨hzl, hzr⟩ := tubes_walk_support_cols h.layer_pos hcol hp hz
    have hzr' := hzr.trans (mul_le_mul_of_nonneg_right (T.tubes_cut_mono hn) hL)
    exact tubes_tube_offset_bound h.δ_le h.width_pos
      (h.curve_bound _ (T.tubes_globalTime_mem h hzl hzr')) (ht z hz)
  have he := strict_midpoint_near hmotion hd
  change |((edgeMidpoint (tubesDartEdge d)).2 - (T.y₀ : ℝ) -
    T.t * ((edgeMidpoint (tubesDartEdge d)).1 - (T.i₀ : ℝ) * T.L)) / T.W| ≤ T.D + 1
  rw [abs_div, abs_of_pos h.width_pos, div_le_iff₀ h.width_pos]
  simp only [tubesDartEdge]
  convert he using 2
  ring

/-- Two fields that agree on the channel region give identical tube minima. -/
theorem vmain_tubeMin_eq {T : TubeSetup} (h : T.Fits) (hcut : T.cut T.K = T.i₀ + T.ℓ)
    {n : ℕ} (hn : n ≤ T.K) {ω η : Config 1}
    (hag : ∀ e ∈ channelRegion T.μ T.t T.r T.L T.i₀ T.ℓ T.y₀ T.D, ω e = η e) :
    tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K n T.f ω =
    tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K n T.f η := by
  have hval (ξ : Config 1) :
      tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀ T.K n T.f ξ =
      ⨅ (p : (latticeGraph 1).Walk (T.anchor 0) (T.anchor n))
        (_ : IsLayeredWalk T.L (T.cut 0) (T.cut n) p ∧ ∀ z ∈ p.support, T.inTube z),
        (T.cost ξ p : EReal) := by
    rw [T.tubes_start_cut]
    let V := fun x : Vertex 1 => ⨅ (p : (latticeGraph 1).Walk x (T.anchor n))
      (_ : IsLayeredWalk T.L T.i₀ (T.cut n) p ∧ ∀ z ∈ p.support, T.inTube z),
      (T.cost ξ p : EReal)
    change V (channelAnchor T.μ T.t T.r T.L T.i₀ T.y₀ 0 (T.f 0)) = V (T.anchor 0)
    congr 1
    simp only [TubeSetup.anchor, TubeSetup.divTime, Nat.cast_zero, zero_mul, zero_div]
  rw [hval, hval]
  apply iInf_congr
  intro p
  apply iInf_congr
  intro hp
  exact congrArg (fun x : ℝ => (x : EReal))
    (tubes_cost_eq_of_darts T.μ T.t p fun d hd =>
      hag _ (tube_walk_dart_mem_region h hcut hn hp.1 hp.2 hd))

/-- The selected strengths agree when the original and changed weights agree on the relevant edges.
-/
theorem vmain_ruleList_eq {T : TubeSetup} (h : T.Fits) (hcut : T.cut T.K = T.i₀ + T.ℓ)
    {ω : Config 1} {fresh : ℕ × ℤ × Fin 2 → Config 1}
    (hag : ∀ e ∈ channelRegion T.μ T.t T.r T.L T.i₀ T.ℓ T.y₀ T.D, T.ω e = ω e)
    (hnew : ∀ c ∈ channelCands T.K T.w T.W T.D,
       ∀ e ∈ edgesWithin T.L (candidateBox T.t T.L T.i₀ T.y₀ T.ℓ T.K c.1 c.2.1 T.w T.R),
         T.fresh c e = fresh c e)
    (σ : ℝ) {n : ℕ} (hn : n ≤ T.K) :
    T.tubesRuleList σ n = ({ T with ω := ω, fresh := fresh } : TubeSetup).tubesRuleList σ n := by
  let T' : TubeSetup := { T with ω := ω, fresh := fresh }
  change T.tubesRuleList σ n = T'.tubesRuleList σ n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (Nat.le_of_succ_le hn)
    let A := curveChoice T.α T.K T.f T.w T.W (T.tubesRuleList σ n)
    have hA : A ⊆ channelCands T.K T.w T.W T.D := by
      intro c hc
      change c ∈ curveChoice T.α T.K T.f T.w T.W (T.tubesRuleList σ n) at hc
      rw [← T.tubes_rule_choices] at hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact T.tubes_grid_is_candidate h ((Finset.mem_range.mp hj).trans_le (Nat.le_of_succ_le hn)) _
    have hfield : ∀ e ∈ channelRegion T.μ T.t T.r T.L T.i₀ T.ℓ T.y₀ T.D,
        gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R T.ω T.fresh A e =
          gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R ω fresh A e := by
      intro e he
      classical
      unfold gluedField
      split
      · rename_i hc
        exact hnew _ (hA hc.choose_spec.1) e hc.choose_spec.2
      · exact hag e he
    have hu := vmain_tubeMin_eq h hcut (Nat.le_of_succ_le hn) hfield
    change T.tubesRuleList σ n ++ [if tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀
      T.K n T.f (gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R T.ω T.fresh A) ≤
      ((σ * n / T.K : ℝ) : EReal) then 0 else 1] =
      T'.tubesRuleList σ n ++ [if tubeMin T.μ T.t T.r T.α T.δ₀ T.L T.i₀ T.ℓ T.y₀
        T.K n T.f (gluedField T.t T.L T.i₀ T.y₀ T.ℓ T.K T.w T.R ω fresh
          (curveChoice T.α T.K T.f T.w T.W (T'.tubesRuleList σ n))) ≤
        ((σ * n / T.K : ℝ) : EReal) then 0 else 1]
    rw [← hprev]
    rw [hu]

end FPPCurvature
