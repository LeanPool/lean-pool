/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Choice
public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import LeanPool.FPPFluctuations.Curvature.Marks.Presc.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import Mathlib.Tactic.Linarith

/-! Field agreement off the chosen boxes and on each tube. -/

@[expose] public section

namespace FPPCurvature.RunSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} (T : RunSetup c)

/-- A dart of a chosen box, indexed by the curve and the short interval. -/
def marked (T : RunSetup c) (l : Fin c) (j : ℕ) (d : (latticeGraph 1).Dart) : Prop :=
  j < T.base.K ∧ tubesDartEdge d ∈ (T.tube l).boxEdges j

theorem runs_field_below
    (hc : T.choice ⊆ channelCands T.base.K T.base.w T.base.W T.base.D)
    (hs : ChannelSuccess T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀ T.base.K
      T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.W
      T.base.H₁ T.base.B₁ T.base.B₂ T.base.Qm T.base.ω T.base.fresh) :
    T.field ≤ T.base.ω := by
  classical
  intro e
  unfold field gluedField
  split
  next he => exact (hs.2 _ (hc he.choose_spec.1)).1 e
  next => exact le_rfl

theorem runs_cost_old {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : ∀ d ∈ p.darts, ∀ l j, ¬ T.marked l j d) :
    T.base.cost T.field p = T.base.cost T.base.ω p := by
  apply tubes_cost_eq_of_darts T.base.μ T.base.t p
  intro d hd
  apply gluedField_apply_of_notMem
  intro a ha he
  obtain ⟨l, j, hj, rfl⟩ := T.runs_mem_choice.mp ha
  exact hp d hd l j ⟨hj, he⟩

theorem runs_field_eq_tube
    (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀)
    (hchoice : IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice)
    {l : Fin c} {n : ℕ} (hn : n ≤ T.base.K)
    {e : Edge 1} (hlayer : layerOf T.base.L e < T.base.cut n)
    (htube : ∀ z ∈ (e : Sym2 (Vertex 1)), (T.tube l).inTube z) :
    T.field e = (T.tube l).field (T.schedule l) n e := by
  classical
  by_cases he : ∃ j < n, e ∈ (T.tube l).boxEdges j
  · obtain ⟨j, hj, hje⟩ := he
    have hc : T.candidate l j ∈ T.choice :=
      T.runs_mem_choice.mpr ⟨l, j, hj.trans_le hn, rfl⟩
    unfold field
    rw [gluedField_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ hchoice.2.1 hc hje]
    exact (TubeSetup.tubes_field_on_box (hfit l) (T.schedule l) hj hje).symm
  · rw [TubeSetup.tubes_field_off_boxes (T := T.tube l) (T.schedule l) (n := n)
      (fun j hj hje => he ⟨j, hj, hje⟩)]
    unfold field
    apply gluedField_apply_of_notMem
    intro a ha hbox
    obtain ⟨l', j, hj, rfl⟩ := T.runs_mem_choice.mp ha
    change e ∈ (T.tube l').boxEdges j at hbox
    have hjn : j < n := by
      by_contra! hnj
      exact hlayer.not_ge (((T.tube l').tubes_cut_mono hnj).trans
        (TubeSetup.tubes_box_layer (hfit l') hbox).1)
    by_cases hll : l = l'
    · subst l'
      exact he ⟨j, hjn, hbox⟩
    · have hvertex : ∃ z, z ∈ (e : Sym2 (Vertex 1)) := by
        cases (e : Sym2 (Vertex 1)) using Sym2.ind with
        | mk x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
      obtain ⟨z, hz⟩ := hvertex
      have hzs := hbox.2 z hz
      exact T.runs_tubes_disjoint hsep hδ hll (T.runs_box_time (hfit l') hj hzs)
        (htube z hz) (TubeSetup.tubes_box_in_tube (hfit l') hj hzs)

theorem runs_cost_tube
    (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀)
    (hchoice : IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice)
    {l : Fin c} {n : ℕ} (hn : n ≤ T.base.K)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut n) p)
    (ht : ∀ z ∈ p.support, (T.tube l).inTube z) :
    T.base.cost T.field p = (T.tube l).cost ((T.tube l).field (T.schedule l) n) p := by
  apply tubes_cost_eq_of_darts T.base.μ T.base.t p
  intro d hd
  refine T.runs_field_eq_tube hfit hsep hδ hchoice hn (hp.1 d hd).2.2 ?_
  intro z hz
  change z ∈ d.edge at hz
  rw [Dart.edge, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact ht _ (p.dart_fst_mem_support_of_mem_darts hd)
  · exact ht _ (p.dart_snd_mem_support_of_mem_darts hd)

end FPPCurvature.RunSetup
