/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzwDecodedEdges
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzxFlankSpan

/-! A Boolean statistic of the binary film, not of its underlying hidden
state or visit-indexed sample. Both extreme flanks must actually be seen. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped NNReal ENNReal
/-- Nonnegative differences of consecutive decoded boundaries. -/
def durations (L R : ℝ) (f : Film) : Lengths := fun i => (decoded L R f
    (i+1)-decoded L R f i).toNNReal
theorem durations_meas (L R : ℝ) : Measurable (durations L R) :=
  Measurable.of_eval
    (fun i =>
      (by fun_prop : Measurable Real.toNNReal).comp
        ((decoded_meas L R (i + 1)).sub (decoded_meas L R i)))
/-- Movie event testing orientation, residual time, unclipped boundaries and all duration bins. -/
def directed (k : ℕ) (u v z L R : ℝ) (J : Set ℝ≥0) : Set Film :=
  {f | f 0=false ∧ decoded L R f 1≤u ∧ -L<decoded L R f (startIx k) ∧ decoded L R f (stopIx k)<R ∧
    durations L R f∈specified k u v z J}
theorem directed_meas (k u v z L R) {J : Set ℝ≥0} (mJ : MeasurableSet J) :
    MeasurableSet (directed k u v z L R J) :=
  (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    ((measurableSet_le (decoded_meas ..) measurable_const).inter
    ((measurableSet_lt measurable_const (decoded_meas ..)).inter ((measurableSet_lt
      (decoded_meas ..) measurable_const).inter
    ((specified_meas _ _ _ _ mJ).preimage (durations_meas ..)))))
theorem origin_color (b : Bool) {s : Lengths} {a : ℝ} (hg : good s) (ha : (s, a) ∈ inside) :
    paintAt true b (s,a) 0=b := by
  have one : edge s 1=(s 0:ℝ) := by simpa [edge_zero] using edge_next s 0
  have e := paint_owns hg b a 0 (n:=0) (by simp [edge_zero,ha.1.le]) (by simpa [one] using ha.2)
  cases b <;> simpa [on,slot] using e
theorem decoded_agrees {k : ℕ} {L R a : ℝ} {s : Lengths} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hg : good s) (ha : (s, a) ∈ inside) (left : -L < edge s (startIx k) - a)
    (right : edge s (stopIx k) - a < R) {i : ℤ} (hi : startIx k ≤ i) (hj : i ≤ stopIx k) :
    decoded L R (paintAt true false (s, a)) i = edge s i - a := by
  rw [decoded_paint hL hR hg ha]; unfold clipped
  have a1 := (edge_strict hg).monotone hi; have a2 := (edge_strict hg).monotone hj
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
theorem reads_flanks {k u v z L R a J} {s : Lengths} (hL : 0 ≤ L) (hR : 0 ≤ R) (hg : good s)
    (ha : (s, a) ∈ inside) (left : -L < edge s (startIx k) - a)
    (right : edge s (stopIx k) - a < R) :
    durations L R (paintAt true false (s, a)) ∈ specified k u v z J ↔
      s ∈ specified k u v z J := by
  have eq (i : Ix) (hi : i ∈ selected (flankA k) (insert 0 (flankB k))) :
    durations L R (paintAt true false (s, a)) (atIx i) = s (atIx i) := by
    obtain ⟨l, r⟩ := active_ix _ _ hi
    unfold durations;
    rw [decoded_agrees hL hR hg ha left right (by omega) r,
      decoded_agrees hL hR hg ha left right l (by omega), edge_next]
    simp
  constructor <;> intro h i hi <;> have H := h i hi
  · change durations _ _ _ (atIx i) ∈ _ at H; rwa [eq i hi] at H
  · change durations _ _ _ (atIx i) ∈ _; rwa [eq i hi]
theorem directed_iff {k u v z L R a J} {s : Lengths} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hg : good s) (ha : (s, a) ∈ inside) (leftRoom : reach k v z ≤ L)
    (room : ∀ t : ℝ≥0,t∈J → u+(t:ℝ)+reach k v z<R) :
    paintAt true false (s,a)∈directed k u v z L R J ↔ (s,a)∈rooted u (specified k u v z J) := by
  have z0 := edge_zero s;have e1 := edge_next s 0;have e2 := edge_next s 1
  norm_num [z0] at e1 e2
  have get (l : -L<edge s (startIx k)-a) (r : edge s (stopIx k)-a<R) {i : ℤ} :=
    decoded_agrees (k:=k) (i:=i) hL hR hg ha l r
  have idx : startIx k≤1 ∧ (1:ℤ)≤stopIx k := by unfold startIx stopIx;omega
  constructor
  · rintro ⟨_,search,l,r,p⟩
    rw [decoded_paint hL hR hg ha,clipped,lt_max_iff] at l
    obtain l := lt_of_lt_of_le (l.resolve_left (lt_irrefl _)) (min_le_right ..)
    rw [decoded_paint hL hR hg ha,clipped,max_lt_iff] at r
    have strictR := r.2;rw [min_lt_iff] at strictR;obtain r := strictR.resolve_left (lt_irrefl _)
    rw [get l r idx.1 idx.2,e1] at search
    exact ⟨(reads_flanks hL hR hg ha l r).mp p,search⟩
  · rintro ⟨given,search⟩
    have spans := span_bound given k le_rfl
    have c := room _ (tested_center given)
    change (s 0:ℝ)-a≤u at search
    have l : -L<edge s (startIx k)-a := by linarith [spans.1,ha.2]
    have r : edge s (stopIx k)-a<R := by linarith [spans.2]
    refine ⟨origin_color false hg ha,?_,?_,?_,(reads_flanks hL hR hg ha l r).mpr given⟩
    · rw [get l r idx.1 idx.2,e1];exact search
    · rw [get l r le_rfl (idx.1.trans idx.2)];exact l
    · rw [get l r (idx.1.trans idx.2) le_rfl];exact r
end A62U12.Ideal
