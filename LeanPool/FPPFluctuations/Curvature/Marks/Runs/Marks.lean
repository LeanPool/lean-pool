/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Join
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Presc.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Marked darts and the short layers of their endpoints. -/

@[expose] public section

namespace FPPCurvature.RunSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} (T : RunSetup c) {u v : Vertex 1} (p : ChannelWalk u v)

/-- The dart at index `i` meets mark `j` of channel `l`. -/
def markAt (i : ℕ) (l : Fin c) (j : ℕ) : Prop :=
  ∃ hi : i < p.darts.length, T.marked l j (getElem p.darts i hi)

/-- The dart at index `i` meets some mark of channel `l`. -/
def visitAt (i : ℕ) (l : Fin c) : Prop :=
  ∃ j, T.markAt p i l j

/-- The vertex at index `i` lies in the tube of channel `l`. -/
def insideAt (l : Fin c) (i : ℕ) : Prop :=
  (T.tube l).inTube (p.getVert i)

theorem runs_mark_sites {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j) :
    p.getVert i ∈ (T.tube l).sites j ∧ p.getVert (i + 1) ∈ (T.tube l).sites j := by
  obtain ⟨hi, _, he⟩ := hm
  obtain ⟨hl, hr⟩ := p.runs_dart_ends i hi
  rw [← hl, ← hr]
  exact ⟨he.2 _ (Sym2.mem_mk_left _ _), he.2 _ (Sym2.mem_mk_right _ _)⟩

theorem runs_visit_endpoints (hfit : ∀ l, (T.tube l).Fits) {i : ℕ} {l : Fin c}
    (hv : T.visitAt p i l) : T.insideAt p l i ∧ T.insideAt p l (i + 1) := by
  obtain ⟨j, hm⟩ := hv
  obtain ⟨ha, hb⟩ := T.runs_mark_sites p hm
  obtain ⟨_, hj, _⟩ := hm
  exact ⟨TubeSetup.tubes_box_in_tube (hfit l) hj ha, TubeSetup.tubes_box_in_tube (hfit l) hj hb⟩

theorem runs_mark_order (hfit : ∀ l, (T.tube l).Fits) {a b : ℤ}
    (hp : IsLayeredWalk T.base.L a b p) {i i' : ℕ} (hii : i ≤ i')
    {l l' : Fin c} {j j' : ℕ} (hm : T.markAt p i l j) (hm' : T.markAt p i' l' j') : j ≤ j' := by
  obtain ⟨hi, _, hm⟩ := hm
  obtain ⟨hi', _, hm'⟩ := hm'
  have h₁ := TubeSetup.tubes_box_layer (hfit l) hm
  have h₂ := TubeSetup.tubes_box_layer (hfit l') hm'
  have h₃ := p.runs_dart_layer_mono hp hii hi hi'
  by_contra! h
  have hc := T.base.tubes_cut_mono (Nat.succ_le_of_lt h)
  exact h₂.2.not_ge ((hc.trans h₁.1).trans h₃)

theorem runs_segment_old {a b : ℕ} (hab : a ≤ b)
    (hclear : ∀ i, a ≤ i → i < b → ∀ l, ¬ T.visitAt p i l) :
    T.base.cost T.field (p.segment a b hab) = T.base.cost T.base.ω (p.segment a b hab) := by
  apply T.runs_cost_old
  intro d hd l j he
  obtain ⟨i, hi, hai, hib, rfl⟩ := (p.runs_segment_mem_darts hab).mp hd
  exact hclear i hai hib l ⟨j, hi, he⟩

theorem runs_between_marks_band (hfit : ∀ l, (T.tube l).Fits)
    {a b : ℤ} (hp : IsLayeredWalk T.base.L a b p)
    {i i' : ℕ} (_hii : i ≤ i') {l l' : Fin c} {j j' : ℕ}
    (hm : T.markAt p i l j) (hm' : T.markAt p i' l' j') {x y : ℕ}
    (hix : i ≤ x) (hxy : x ≤ y) (hyi : y ≤ i' + 1) :
    IsLayeredWalk T.base.L (T.base.cut j) (T.base.cut (j' + 1)) (p.segment x y hxy) := by
  obtain ⟨hi, _, hbox⟩ := hm
  obtain ⟨hi', _, hbox'⟩ := hm'
  have hseg := p.runs_segment_band hp hxy
  refine ⟨fun d hd => ?_, hseg.2⟩
  obtain ⟨k, hk, hxk, hky, rfl⟩ := (p.runs_segment_mem_darts hxy).mp hd
  exact ⟨(hseg.1 _ hd).1,
    (TubeSetup.tubes_box_layer (hfit l) hbox).1.trans (p.runs_dart_layer_mono hp (hix.trans hxk) hi
      hk),
    (p.runs_dart_layer_mono hp (by omega) hk hi').trans_lt (TubeSetup.tubes_box_layer (hfit l')
      hbox').2⟩

theorem runs_before_mark_band (hfit : ∀ l, (T.tube l).Fits)
    {b : ℤ} (hp : IsLayeredWalk T.base.L (T.base.cut 0) b p)
    {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j) {x y : ℕ}
    (hxy : x ≤ y) (hyi : y ≤ i + 1) :
    IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut (j + 1)) (p.segment x y hxy) := by
  obtain ⟨hi, _, hbox⟩ := hm
  have hseg := p.runs_segment_band hp hxy
  refine ⟨fun d hd => ?_, hseg.2⟩
  obtain ⟨k, hk, _, _, rfl⟩ := (p.runs_segment_mem_darts hxy).mp hd
  exact ⟨(hseg.1 _ hd).1, (hseg.1 _ hd).2.1,
    (p.runs_dart_layer_mono hp (by omega) hk hi).trans_lt (TubeSetup.tubes_box_layer (hfit l)
      hbox).2⟩

theorem runs_after_mark_band (hfit : ∀ l, (T.tube l).Fits)
    {a : ℤ} (hp : IsLayeredWalk T.base.L a (T.base.cut T.base.K) p)
    {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j) {x y : ℕ}
    (hix : i ≤ x) (hxy : x ≤ y) :
    IsLayeredWalk T.base.L (T.base.cut j) (T.base.cut T.base.K) (p.segment x y hxy) := by
  obtain ⟨hi, _, hbox⟩ := hm
  have hseg := p.runs_segment_band hp hxy
  refine ⟨fun d hd => ?_, hseg.2⟩
  obtain ⟨k, hk, hxk, _, rfl⟩ := (p.runs_segment_mem_darts hxy).mp hd
  exact ⟨(hseg.1 _ hd).1,
    (TubeSetup.tubes_box_layer (hfit l) hbox).1.trans (p.runs_dart_layer_mono hp (hix.trans hxk) hi
      hk),
    (hseg.1 _ hd).2.2⟩

theorem runs_mark_noncuts (hL : 2 ≤ T.base.L) {i : ℕ} {l : Fin c} {j : ℕ}
    (hm : T.markAt p i l j) :
    ¬ ((T.base.L : ℤ) ∣ (p.getVert i).1 ∧ (T.base.L : ℤ) ∣ (p.getVert (i + 1)).1) := by
  obtain ⟨hi, _, he⟩ := hm
  obtain ⟨hl, hr⟩ := p.runs_dart_ends i hi
  rw [← hl, ← hr]
  exact runs_dart_not_two_cuts hL _ he.1

theorem runs_mark_bounds {i : ℕ} {l : Fin c} {j : ℕ} (hm : T.markAt p i l j) :
    i < p.length ∧ j < T.base.K := by
  obtain ⟨hi, hj, _⟩ := hm
  exact ⟨p.length_darts ▸ hi, hj⟩

end FPPCurvature.RunSetup
