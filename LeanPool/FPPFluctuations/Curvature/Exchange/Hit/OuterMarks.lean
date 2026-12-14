/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.SelectRows
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.TimeOrder
import Mathlib.Tactic.Linarith

/-! Once the outer rows are followed, their endpoints are the extremal marks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem hit_visiting_single_dart_of_mark {L : ℕ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (box : Fin 4 → Set (Vertex 1))
    (n : ℕ) (hn : n < p.darts.length) (h : hitMarkedDart L box (getElem p.darts n hn)) :
    ∃ j, VisitsBox L (box j) ((p.drop n).take 1) := by
  obtain ⟨j, h⟩ := h
  have hm : 0 < ((p.darts.drop n).take 1).length := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨j, getElem p.darts n hn, ?_, h⟩
  rw [Walk.darts_take, Walk.darts_drop]
  simpa only [List.getElem_take, List.getElem_drop, Nat.add_zero] using List.getElem_mem hm

/-- A mark earlier than the first dart of row zero, or later than the final dart of row three,
cannot be a box mark since every visit lies in its row interval. It also cannot be a central
mark since chronological order allows backtracking by at most one layer. -/
theorem hit_extremal_positions_eq_outer {L d m : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t r D ε : ℝ) (o : Site) (W : OptionWalk L d m o.1 κ) (box : Fin 4 → Set (Vertex
    1))
    (hL : 1 ≤ L) (hr : 0 < r) (htime : ε + (L : ℝ) / r < 1)
    (a b : ℕ) (ha : a ≤ W.pre.length)
    (hpre : 0 < W.pre.length) (hpost : 0 < W.post.length)
    (hstart : scaledU (siteVertex L d o) r (W.pre.getVert a) ≤ -2 + ε)
    (hend : 2 - ε ≤ scaledU (siteVertex L d o) r (W.post.getVert b))
    (hvisits : ∀ j n, HitOptionPosition.VisitsAt W (box j) n →
      a ≤ n ∧ n < (HitOptionPosition.post b).index W)
    (p q : HitOptionPosition)
    (hp : p.IsMarked W box (fun v =>
      |scaledU (siteVertex L d o) r v| ≤ 1 ∧ |scaledY μ t (siteVertex L d o) r v| ≤ D + 2))
    (hq : q.IsMarked W box (fun v =>
      |scaledU (siteVertex L d o) r v| ≤ 1 ∧ |scaledY μ t (siteVertex L d o) r v| ≤ D + 2))
    (hbefore : p.index W ≤ a) (hafter : (HitOptionPosition.post b).index W ≤ q.index W) :
    p = .pre a ∧ q = .post b := by
  let O := siteVertex L d o
  constructor
  · cases p with
    | pre n =>
      change n ≤ a at hbefore
      suffices h : a ≤ n by congr 1; omega
      by_contra! h
      rcases hp.2 with hc | ⟨j, hj, hjn, hm⟩
      · have hu := hit_layered_time_backtrack hL W.pre W.pre_layered hpre hbefore ha O hr
        linarith only [hu, (abs_le.mp hc.1).1, hstart, htime]
      · obtain ⟨k, hk⟩ := hit_visiting_single_dart_of_mark W.pre box j hj hm
        have hle := (hvisits k j (Or.inl hk)).1
        omega
    | mid n => simp only [HitOptionPosition.index] at hbefore; omega
    | post n => simp only [HitOptionPosition.index] at hbefore; omega
  · cases q with
    | pre n =>
      simp only [HitOptionPosition.index] at hafter
      have hh := hq.1
      omega
    | mid n =>
      simp only [HitOptionPosition.index] at hafter
      have hh := hq.1
      omega
    | post n =>
      simp only [HitOptionPosition.index] at hafter
      have hn : n ≤ W.post.length := hq.1
      suffices h : n ≤ b by congr 1; omega
      by_contra! h
      rcases hq.2 with hc | ⟨j, hj, hjn, hm⟩
      · have hu := hit_layered_time_backtrack hL W.post W.post_layered hpost
          (show b ≤ n by omega) hn O hr
        linarith only [hu, (abs_le.mp hc.1).2, hend, htime]
      · obtain ⟨k, hk⟩ := hit_visiting_single_dart_of_mark W.post box j hj hm
        have hlt := (hvisits k ((HitOptionPosition.post j).index W) (Or.inr ⟨j, rfl, hk⟩)).2
        simp only [HitOptionPosition.index] at hlt
        omega

end FPPCurvature
