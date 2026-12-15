/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.GapBounds
public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Budget
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Visits
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-! Applying the run and gap charges to the visits of a given layered walk. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

namespace RunSetup

variable {c : ℕ} (T : RunSetup c) {u v : Vertex 1} (p : ChannelWalk u v)

/-- The least witness index `j` of a mark at dart `i`, with zero as the fallback. -/
noncomputable def visitIndex (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j l, T.markAt p i l j then Nat.find h else 0

/-- Rescaled cost in the glued field of the segment from the start through vertex `i`. -/
noncomputable def prefixCost (i : ℕ) : ℝ :=
  T.base.scaledCost T.field (p.segment 0 i (Nat.zero_le i))

theorem runs_prefixCost_zero : T.prefixCost p 0 = 0 := by
  have hn : p.segment 0 0 le_rfl = Walk.nil := by
    apply Walk.darts_injective
    simp only [p.runs_segment_darts, Nat.sub_self, List.take_zero, Walk.darts_nil]
  rw [prefixCost, hn, TubeSetup.scaledCost, TubeSetup.tubes_cost_nil, zero_div]

theorem runs_prefixCost_end : T.prefixCost p p.length = T.base.scaledCost T.field p :=
  T.base.runs_scaledCost_whole T.field p

theorem runs_prefixCost_sub {a b : ℕ} (hab : a ≤ b) :
    T.prefixCost p b - T.prefixCost p a = T.base.scaledCost T.field (p.segment a b hab) := by
  rw [prefixCost, prefixCost, T.base.runs_scaledCost_split T.field p (Nat.zero_le a) hab,
    add_sub_cancel_left]

theorem runs_index_eq (hfit : ∀ l, (T.tube l).Fits) {a b : ℤ}
    (hp : IsLayeredWalk T.base.L a b p) {i j : ℕ} {l : Fin c} (hm : T.markAt p i l j) :
    T.visitIndex p i = j := by
  classical
  have h : ∃ j l, T.markAt p i l j := ⟨j, l, hm⟩
  unfold visitIndex
  rw [dite_eq_left h]
  obtain ⟨m, hm'⟩ := Nat.find_spec h
  exact le_antisymm (T.runs_mark_order p hfit hp le_rfl hm' hm)
    (T.runs_mark_order p hfit hp le_rfl hm hm')

theorem runs_visit_index (hfit : ∀ l, (T.tube l).Fits) {a b : ℤ}
    (hp : IsLayeredWalk T.base.L a b p) {i : ℕ} {l : Fin c} (hv : T.visitAt p i l) :
    T.markAt p i l (T.visitIndex p i) := by
  obtain ⟨j, hj⟩ := hv
  rwa [T.runs_index_eq p hfit hp hj]

end RunSetup

namespace RunAnalysis

variable {c : ℕ} {T : RunSetup c} {η M : ℝ} (A : RunAnalysis T η M)
variable {u v : Vertex 1} (p : ChannelWalk u v)
variable (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p)

include A hp

theorem runs_exists_mark (hη : η ≤ 1) {H : ℝ} (hHM : H ≤ M)
    (hvis : VisitsBox T.base.L (⋃ a ∈ T.choice,
      candidateBox T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K a.1 a.2.1 T.base.w
        T.base.R) p)
    (hcost : T.base.scaledCost T.field p ≤ -T.S + H) :
    ∃ i < p.length, ∃ l, T.visitAt p i l := by
  by_contra! h
  obtain ⟨visit, hv, _⟩ := p.runs_visitsBox_iff_list.mp hvis
  obtain ⟨hmem, hsite⟩ := p.runs_layerBoxVisit_support hv
  obtain ⟨box, ha, hzbox⟩ := Set.mem_iUnion₂.mp hsite
  obtain ⟨l, j, hj, rfl⟩ := T.runs_mem_choice.mp ha
  have hbounded := A.runs_box_bounded hj hzbox
  obtain ⟨i, hiV, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  rw [← hiV] at hbounded
  have hprefix := (p.runs_segment_band hp (Nat.zero_le i))
  have hsuffix := p.runs_segment_band hp hi
  have hc₁ := A.runs_gap_lower A.Kpos le_rfl hη _ hprefix (Or.inr hbounded)
  have hc₂ := A.runs_gap_lower A.Kpos le_rfl hη _ hsuffix (Or.inl hbounded)
  have he₁ := T.runs_segment_old p (Nat.zero_le i) (fun k _ hk => h k (hk.trans_le hi))
  have he₂ := T.runs_segment_old p hi (fun k _ hk => h k hk)
  rw [Nat.sub_zero, TubeSetup.scaledCost, ← he₁, ← TubeSetup.scaledCost] at hc₁
  rw [Nat.sub_zero, TubeSetup.scaledCost, ← he₂, ← TubeSetup.scaledCost] at hc₂
  have hsum := T.base.runs_scaledCost_split T.field p (Nat.zero_le i) hi
  rw [T.base.runs_scaledCost_whole] at hsum
  rw [A.choiceCost] at hcost
  linarith only [hsum, hc₁, hc₂, hcost, hHM, A.scales.no_marks]

theorem runs_end_prefix {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j)
    (hclear : ∀ k < i, ∀ m, ¬ T.visitAt p k m) :
    IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut (j + 1)) (p.segment 0 i (Nat.zero_le i)) ∧
      T.base.scaledCost T.base.ω (p.segment 0 i (Nat.zero_le i)) =
        T.prefixCost p i := by
  refine ⟨T.runs_before_mark_band p A.fit hp hm (Nat.zero_le i) (Nat.le_succ i), ?_⟩
  unfold RunSetup.prefixCost TubeSetup.scaledCost
  rw [T.runs_segment_old p (Nat.zero_le i) (fun k _ hk => hclear k hk)]

theorem runs_end_suffix {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j)
    (hclear : ∀ k, i < k → k < p.length → ∀ m, ¬ T.visitAt p k m) :
    let hi := Nat.succ_le_of_lt (T.runs_mark_bounds p hm).1
    IsLayeredWalk T.base.L (T.base.cut j) (T.base.cut T.base.K) (p.segment (i + 1) p.length hi) ∧
      T.base.scaledCost T.base.ω (p.segment (i + 1) p.length hi) = T.prefixCost p p.length -
        T.prefixCost p (i + 1) := by
  intro hi
  refine ⟨T.runs_after_mark_band p A.fit hp hm (Nat.le_succ i) hi, ?_⟩
  rw [T.runs_prefixCost_sub p hi, TubeSetup.scaledCost, TubeSetup.scaledCost,
    T.runs_segment_old p hi (fun k hk hk' => hclear k (by omega) hk')]

theorem runs_single {H : ℝ} (hη : η ≤ 1) (hηδ : 3 * η ≤ T.base.δ₀ / 20) (hM : 0 ≤ M)
    (hδM : (M + 3 * η) * η ≤ T.base.c₁ * (T.base.δ₀ / 20))
    (hlarge : H + 2 * T.base.D + 4 * η < M) (hMD : T.base.D + η ≤ M)
    (hcost : T.base.scaledCost T.field p ≤ -T.S + H)
    (hvisit : ∃ i < p.length, ∃ l, T.visitAt p i l) :
    ∃ r : ChannelRun p.length (T.visitAt p) (T.insideAt p),
      (∀ i < r.first, ∀ l, ¬ T.visitAt p i l) ∧
      (∀ i, r.last < i → i < p.length → ∀ l, ¬ T.visitAt p i l) := by
  obtain ⟨r, hr, ⟨tail⟩⟩ := runs_decompose (fun i l => T.runs_visit_endpoints p A.fit (i :=
    i) (l := l)) hvisit
  let C := T.prefixCost p
  let J := T.visitIndex p
  have hfinal (s : ChannelRun p.length (T.visitAt p) (T.insideAt p))
      (hs : ∀ i, s.last < i → i < p.length → ∀ l, ¬ T.visitAt p i l) :
      -η ≤ C p.length - C (s.last + 1) + T.base.missedCharge * (T.base.K - (J s.last + 1 : ℝ)) := by
    have hm := T.runs_visit_index p A.fit hp s.lastVisit
    obtain ⟨hl, he⟩ := A.runs_end_suffix p hp hm hs
    have hJ := (T.runs_mark_bounds p hm).2
    have hh := A.runs_gap_lower hJ le_rfl hη _ hl (Or.inl
      (A.runs_box_bounded hJ (T.runs_mark_sites p hm).2))
    have hc := T.base.runs_end_charge A.scales (by omega) (by omega) hh
    rw [he, Nat.cast_sub hJ.le] at hc
    linarith only [hc]
  have hrun (s : ChannelRun p.length (T.visitAt p) (T.insideAt p)) :
      -T.base.D - η ≤ C (s.last + 1) - C s.first + T.base.missedCharge * ((J s.last : ℝ) + 1 - J
        s.first) := by
    dsimp only [C]
    rw [T.runs_prefixCost_sub p (s.ordered.trans (Nat.le_succ _))]
    exact A.runs_charged_run_weak p hp s.ordered (T.runs_visit_index p A.fit hp s.firstVisit)
      (T.runs_visit_index p A.fit hp s.lastVisit) s.stays
  have hswitch (s s' : ChannelRun p.length (T.visitAt p) (T.insideAt p))
      (hord : s.last < s'.first)
      (hclear : ∀ i, s.last < i → i < s'.first → ∀ l, ¬ T.visitAt p i l)
      (hoff : s.curve = s'.curve → ∃ i, s.last + 1 ≤ i ∧ i ≤ s'.first ∧ ¬ T.insideAt p s.curve i) :
      M ≤ C s'.first - C (s.last + 1) + T.base.missedCharge * ((J s'.first : ℝ) - (J s.last + 1 :
        ℝ)) := by
    have hm := T.runs_visit_index p A.fit hp s.lastVisit
    have hm' := T.runs_visit_index p A.fit hp s'.firstVisit
    have hab := T.runs_mark_order p A.fit hp hord.le hm hm'
    have hKb := (T.runs_mark_bounds p hm').2
    let gap := p.segment (s.last + 1) s'.first hord
    have hg := T.runs_between_marks_band p A.fit hp hord.le hm hm' (Nat.le_succ _) hord
      (Nat.le_succ _)
    have hcost' := A.runs_switch_charge (Nat.lt_succ_of_le hab) hKb hη hηδ hM hδM gap hg
      (T.runs_mark_sites p hm).2 (by simpa only [Nat.succ_sub_one] using (T.runs_mark_sites p
        hm').1) (by
        intro heq
        obtain ⟨i, hi, hi', hn⟩ := hoff heq
        exact ⟨p.getVert i, (p.runs_segment_support hord (s'.ordered.trans s'.beforeEnd.le)).mpr
          ⟨i, hi, hi', rfl⟩, hn⟩)
    have hold := T.runs_segment_old p hord (fun k hk hk' => hclear k (by omega) hk')
    have hcast : (((J s'.first + 1 - J s.last : ℕ) : ℝ) - 2) =
        (J s'.first : ℝ) - (J s.last + 1 : ℝ) := by
      rw [Nat.cast_sub (hab.trans (Nat.le_succ _)), Nat.cast_succ]
      ring
    rw [hcast] at hcost'
    dsimp only [C]
    rw [T.runs_prefixCost_sub p hord, TubeSetup.scaledCost, hold, ← TubeSetup.scaledCost]
    exact hcost'
  have hbudget := runs_tail_budget C (fun i => (J i : ℝ)) T.base.K T.base.missedCharge T.base.D η M
    hMD hrun hfinal hswitch tail
  have hm := T.runs_visit_index p A.fit hp r.firstVisit
  obtain ⟨hpre, he⟩ := A.runs_end_prefix p hp hm hr
  have hJ := (T.runs_mark_bounds p hm).2
  have hlow := A.runs_gap_lower (Nat.zero_lt_succ _) hJ hη _ hpre (Or.inr
    (A.runs_box_bounded hJ (T.runs_mark_sites p hm).1))
  have hstart := T.base.runs_end_charge A.scales (Nat.succ_pos _) hJ hlow
  rw [he, Nat.cast_succ] at hstart
  have hh : ¬ ¬ tail.isLast := by
    intro ht
    have hB := hbudget.2 ht
    change M - 2 * T.base.D - 3 * η ≤ T.prefixCost p p.length - T.prefixCost p r.first +
      T.base.missedCharge * (T.base.K - (J r.first : ℝ)) at hB
    rw [T.runs_prefixCost_end] at hB
    rw [A.choiceCost] at hcost
    change _ ≤ T.prefixCost p r.first +
      T.base.missedCharge * ((J r.first : ℝ) + 1 - 1) at hstart
    linarith only [hB, hcost, hstart, hlarge]
  cases tail with
  | last r hs => exact ⟨r, hr, hs⟩
  | next r s hord hclear hbreak tail => exact (hh (fun h => h)).elim

end RunAnalysis
end FPPCurvature
