/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveDescend
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveTracks
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePushCharts
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveRealize

/-!
# Descending through the one-vertex image

Only colours in the image need to move to a common point. All these
vertices are joined in the image of the source nerve. The other
vertices stay fixed even when the target is disconnected.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve.Coloring
universe u

variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J]
    {V : K → Set X} {U : J → Set Y} {φ : K → J} (C : Coloring V U φ)
    (S : C.plan.Space.{u}) (ne : ∀ i, (V i).Nonempty)

variable [Fintype J] {Z : Type*} [TopologicalSpace Z]

include C in
theorem based [PathConnectedSpace (Nerve V)] (ne : ∀ i, (V i).Nonempty)
    (neU : ∀ j, (U j).Nonempty) (b : C(Nerve U, Z)) :
    ∃ (d : C(Nerve U, Z)) (z : Z), b.Homotopic d ∧ ∀ i, d (vertex U neU (φ i)) = z := by
  classical
  let a := Classical.arbitrary (Nerve V)
  let z := b (C.push a)
  let w (j : J) := if j ∈ range φ then z else b (vertex U neU j)
  have path (j : J) : Joined (b (vertex U neU j)) (w j) := by
    unfold w
    split
    · rename_i h
      obtain ⟨i, rfl⟩ := h
      rw [← C.push_vertex ne neU]
      obtain ⟨p⟩ := PathConnectedSpace.joined (vertex V ne i) a
      exact ⟨p.map (b.comp C.push).continuous⟩
    · exact ⟨Path.refl _⟩
  obtain ⟨d, h, hd⟩ := moveVertices U neU b w path
  exact ⟨d, z, h, fun i => (hd _).trans (ite_eq_left (mem_range_self i))⟩

theorem based_factor [PathConnectedSpace (Nerve V)] (neU : ∀ j, (U j).Nonempty)
    (D : C.Charts S ne) (points : ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val)
    (b : C(Nerve U, Z)) :
    ∃ r : C(S.B.stage.carrier, Z),
      (b.comp (C.push.comp D.map)).Homotopic (r.comp S.f) := by
  obtain ⟨d, z, h, hd⟩ := C.based ne neU b
  let H := d.comp (C.push.comp D.map)
  obtain ⟨r, hr⟩ := C.descend S points H z
    (fun l => d.comp (line l.val)) (fun j => d.comp (tri j.val))
    (fun i => by simp only [H, ContinuousMap.comp_apply, D.point, C.push_vertex ne neU, hd])
    (fun e t => by simp only [H, ContinuousMap.comp_apply, D.edge, C.push_line]; rfl)
    (fun a t => by simp only [H, ContinuousMap.comp_apply, D.face, C.push_tri]; rfl)
  have he : H = r.comp S.f := ContinuousMap.ext hr
  exact ⟨r, he ▸ (show (b.comp (C.push.comp D.map)).Homotopic H from h.comp (.refl _))⟩

end WhiteheadDirect.Nerve.Coloring
