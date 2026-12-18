/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotTarget
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotRose
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanDrop

/-!
# Descending a projection square to the expanded target

Choose one source copy of each target disk. On its boundary the source
projection already agrees with the graph projection. Both use the same
time change, so this gives compatibility on the target without reading
the attaching words again.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {H : Finset (Fin m.dirs)} {ess : m.Essential}
    {S : (P.expand H ess).Space.{u}} {T : (P.expandTarget H ess).Space.{u}}

theorem ExpandedMap.square (g : P.ExpandedMap H ess S T)
    {Y : Type u} [TopologicalSpace Y] (p : C(S.A.stage.carrier, Y))
    (b : Attachment Y (Fin m.faces) 2)
    {F : GraphSpace.{u} Unit (Fin m.letters) (fun _ => ())}
    {D : GraphDrop (m.baseVertex H) (fun _ : Fin m.letters × Bool => ())}
    (f : D.Map T.G F) (base : F.space ≃ₜ b.lower)
    {keep : m.expandPos H → Bool} (d : Scale (P.expandWords H) keep)
    (edge : ∀ e t, p (S.A.base (S.G.path e t)).val =
      (base (f.f ((P.expandTarget H ess).walk T.G (m.expandLabel (e, true)) t))).val)
    (disk : ∀ j z, p (S.A.disks.chart j z) = b.chart j.1 (Pause.phi (d.time j.1) z)) :
    ∃ r : C(T.A.stage.carrier, Y), p = r.comp g.map ∧
      (Set.InjOn (m.baseVertex H) {a | a.1 ∈ D.R} → ForestCollapse r) := by
  have lower (x : S.G.space) : ∃ y : T.G.space,
      g.map (S.A.base x).val = (T.A.base y).val ∧ p (S.A.base x).val = (base (f.f y)).val := by
    have cover : ∃ e t, S.G.path e t = x := by
      rcases S.G.cover x with ⟨⟨v, _|_⟩, hv⟩|he
      · exact ⟨.inr v, 0, (S.G.zero (.inr v)).trans hv⟩
      · exact ⟨.inr v, 1, (S.G.one (.inr v)).trans hv⟩
      · exact he
    obtain ⟨e, t, rfl⟩ := cover
    exact ⟨_, g.edge (e, true) t, edge e t⟩
  have rim : T.Compatible f b base (Equiv.refl _) d := by
    intro j z hz y hy
    let a : Σ j : Fin m.faces, Fin (m.X.k j) := ⟨j.1, ⟨0, m.pos j.1⟩⟩
    obtain ⟨x, hx⟩ := S.A.base.surjective ⟨S.A.disks.chart a z, S.A.disks.boundary _ _ hz⟩
    have eq : (S.A.base x).val = S.A.disks.chart a z := congrArg Subtype.val hx
    obtain ⟨u, hu, hp⟩ := lower x
    have he : u = y := T.A.base.injective (Subtype.ext
      (hu.symm.trans ((congrArg g.map eq).trans ((g.disk a z).trans hy))))
    subst u
    exact (disk a z).symm.trans ((congrArg p eq.symm).trans hp)
  obtain ⟨r, low, chart, _, _, forest⟩ := T.drop f b base (Equiv.refl _) d rim
  refine ⟨r, ?_, forest⟩
  apply ContinuousMap.ext
  intro x
  obtain ⟨y|⟨j, z⟩, rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨w, rfl⟩ := S.A.base.surjective y
    obtain ⟨u, hu, hp⟩ := lower w
    exact hp.trans ((low u).symm.trans (congrArg r hu.symm))
  · exact (disk j z).trans
      ((chart ⟨j.1, (0 : Fin 1)⟩ z).symm.trans (congrArg r (g.disk j z).symm))

end WhiteheadDirect.Model.Polygon
