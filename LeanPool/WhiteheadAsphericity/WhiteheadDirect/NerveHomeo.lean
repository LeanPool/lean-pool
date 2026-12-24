/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveRealize
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveOnto
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveInjective

/-!
# The homeomorphism from a triangular plan to its geometric nerve

Open cells are distinguished by support. The bound on multiplicity
ensures that every point of the nerve belongs to one of these cells.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve.Coloring.Charts
universe u

variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J]
    {V : K → Set X} {U : J → Set Y} {φ : K → J} {C : Coloring V U φ}
    {S : C.plan.Space.{u}} {ne : ∀ i, (V i).Nonempty} (D : C.Charts S ne)

theorem injective : Function.Injective D.map := by
  have open_cells (x : S.A.stage.carrier) :
      (∃ i, (S.A.base (S.G.point i)).val = x) ∨
      (∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ (S.A.base (S.G.path e t)).val = x) ∨
      ∃ a z, ‖z.val‖ < 1 ∧ S.A.disks.chart a z = x := by
    have lower (y : S.A.disks.lower) :
        (∃ i, (S.A.base (S.G.point i)).val = y.val) ∨
        ∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ (S.A.base (S.G.path e t)).val = y.val := by
      obtain ⟨g, rfl⟩ := S.A.base.surjective y
      rcases S.G.cover g with ⟨i, rfl⟩|⟨e, t, rfl⟩
      · exact .inl ⟨i, rfl⟩
      by_cases h0 : t = 0
      · rw [h0, S.G.zero]
        exact .inl ⟨_, rfl⟩
      by_cases h1 : t = 1
      · rw [h1, S.G.one]
        exact .inl ⟨_, rfl⟩
      exact .inr ⟨e, t, h0, h1, rfl⟩
    obtain ⟨y|⟨a, z⟩, rfl⟩ := S.A.disks.quotient.surjective x
    · exact (lower y).imp_right Or.inl
    rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
    · exact .inr (.inr ⟨a, z, hz, rfl⟩)
    · exact (lower ⟨_, S.A.disks.boundary a z hz⟩).imp_right Or.inl
  intro x y he
  rcases open_cells x with ⟨i, rfl⟩|⟨e, s, hs0, hs1, rfl⟩|⟨a, z, hz, rfl⟩ <;>
    rcases open_cells y with ⟨j, rfl⟩|⟨f, t, ht0, ht1, rfl⟩|⟨b, w, hw, rfl⟩ <;>
    simp only [D.point, D.edge, D.face] at he
  · rw [vertex_inj V ne he]
  · exact (line_ne_vertex ne f t ht0 ht1 i he.symm).elim
  · exact (tri_ne_vertex ne b w hw i he.symm).elim
  · exact (line_ne_vertex ne e s hs0 hs1 j he).elim
  · obtain ⟨rfl, rfl⟩ := line_inj e f s t hs0 hs1 he
    rfl
  · exact (tri_ne_line b w hw e s he.symm).elim
  · exact (tri_ne_vertex ne a z hz j he).elim
  · exact (tri_ne_line a z hz f t he).elim
  · obtain ⟨rfl, rfl⟩ := tri_inj a b z w hz he
    rfl

variable (h : ∀ y : Nerve V, {i | 0 < y.val i}.ncard ≤ 3)

include h in
theorem bijective : Function.Bijective D.map := by
  refine ⟨D.injective, fun y => ?_⟩
  rcases C.onto ne h y with ⟨i, rfl⟩|⟨e, t, rfl⟩|⟨a, z, rfl⟩
  · exact ⟨_, D.point i⟩
  · exact ⟨_, D.edge e t⟩
  · exact ⟨_, D.face a z⟩

include h in
/-- Identify the realized CW stage with the barycentric nerve. -/
def homeo : S.A.stage.carrier ≃ₜ Nerve V := by
  letI := S.A.finite
  letI : CompactSpace S.A.stage.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (D.bijective h))
    D.map.continuous

theorem homeo_apply (x : S.A.stage.carrier) : D.homeo h x = D.map x := rfl

end WhiteheadDirect.Nerve.Coloring.Charts
