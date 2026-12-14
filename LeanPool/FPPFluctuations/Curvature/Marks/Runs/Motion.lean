/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.GapBounds
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-! Closeness to the selected curve at every vertex of a short gap. -/

public section

namespace FPPCurvature.RunAnalysis

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} {T : RunSetup c} {η M : ℝ} (A : RunAnalysis T η M)

include A

theorem runs_short_gap_time {l : Fin c} {a b j : ℕ}
    (hab : a < b) (hb : b ≤ T.base.K) (hspan : T.base.shortSpan (b - a))
    (haj : a ≤ j) (hjb : j + 1 ≤ b)
    {u v : Vertex 1} (q : ChannelWalk u v)
    (hq : IsLayeredWalk T.base.L (T.base.cut a) (T.base.cut b) q)
    {x : Vertex 1} (hx : x ∈ q.support) (hxbox : x ∈ (T.tube l).sites j)
    {z : Vertex 1} (hz : z ∈ q.support) :
    (a : ℝ) * T.base.α / T.base.K ≤ T.base.time z ∧
      T.base.time z ≤ (b : ℝ) * T.base.α / T.base.K ∧
      |T.f l (T.base.time z) - T.f l (T.base.time x)| ≤ η := by
  have hc := T.base.runs_support_cols_of_anchor (one_le_two.trans A.Lpos) q hq
    ⟨x, hx, runs_box_within (T := T) haj hjb hxbox⟩
  have ht := T.base.runs_time_between_cuts A.Kpos (A.fit l).r_pos (A.fit l).length_eq (hc z hz)
  obtain ⟨hx', hz', hdiff⟩ := TubeSetup.runs_time_span (A.fit l) A.αle hab.le hb (hc x hx) (hc z hz)
  exact ⟨ht.1, ht.2, TubeSetup.runs_short_variation (A.fit l) (A.runs_tube_scales l) hspan hx' hz'
    hdiff⟩

theorem runs_gap_stays_close {l : Fin c} {a b j : ℕ}
    (hab : a < b) (hb : b ≤ T.base.K) (hspan : T.base.shortSpan (b - a))
    (haj : a ≤ j) (hjb : j + 1 ≤ b)
    {u v : Vertex 1} (q : ChannelWalk u v)
    (hq : IsLayeredWalk T.base.L (T.base.cut a) (T.base.cut b) q)
    {B ξ : ℝ} (hB : T.base.scaledCost T.base.ω q ≤ B) (hBη : 0 ≤ B + η)
    (hξ : (B + 2 * η) * η ≤ T.base.c₁ * ξ) (hsmall : η + ξ ≤ 1)
    (hbox : u ∈ (T.tube l).sites j ∨ v ∈ (T.tube l).sites j) :
    ∀ z ∈ q.support, |T.base.height z - T.f l (T.base.time z)| ≤ 2 * η + ξ := by
  intro z hz
  have hj : j < T.base.K := (Nat.lt_of_succ_le hjb).trans_le hb
  obtain ⟨hl, hr⟩ := T.base.runs_motion_all A.runs_oldTests A.scales A.cpos hab hb hspan
    q hq hB A.ηpos hBη hξ hsmall hz
  suffices ∀ x ∈ q.support, x ∈ (T.tube l).sites j → |T.base.height z - T.base.height x| ≤ ξ →
      |T.base.height z - T.f l (T.base.time z)| ≤ 2 * η + ξ by
    rcases hbox with hu | hv
    · exact this u q.start_mem_support hu (hl (A.runs_box_bounded hj hu))
    · exact this v q.end_mem_support hv (hr (A.runs_box_bounded hj hv))
  intro x hx hxbox hzx
  have hvar := (A.runs_short_gap_time hab hb hspan haj hjb q hq hx hxbox hz).2.2
  have hclose := A.runs_box_close hj hxbox
  have htri := (abs_sub_le (T.base.height z) (T.base.height x) (T.f l (T.base.time z))).trans
    (add_le_add_right (abs_sub_le (T.base.height x) (T.f l (T.base.time x)) (T.f l (T.base.time
      z))) _)
  rw [abs_sub_comm (T.f l (T.base.time x)) (T.f l (T.base.time z))] at htri
  linarith only [htri, hvar, hclose, hzx]

end FPPCurvature.RunAnalysis
