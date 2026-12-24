/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceData

/-!
# Descending compatible vertex and edge maps

The graph is a compact Hausdorff quotient of the finite sum of its
vertices and closed intervals. Endpoint compatibility suffices for
descent to an arbitrary topological space.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.GraphSpace
universe u

variable {V E : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v)
  [Finite V] [Finite E] {Y : Type*} [TopologicalSpace Y]

theorem glue (p : V → Y) (q : E → C(I, Y))
    (zero : ∀ e, q e 0 = p (v (e, true))) (one : ∀ e, q e 1 = p (v (e, false))) :
    ∃ f : C(G.space, Y), (∀ i, f (G.point i) = p i) ∧ ∀ e t, f (G.path e t) = q e t := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let d : C(V ⊕ (Σ _ : E, I), G.space) :=
    ⟨Sum.elim G.point (fun z => G.path z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
        continuous_sigma fun e => (G.path e).continuous⟩⟩
  let u : C(V ⊕ (Σ _ : E, I), Y) :=
    ⟨Sum.elim p (fun z => q z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
        continuous_sigma fun e => (q e).continuous⟩⟩
  have hd : IsQuotientMap d := by
    refine IsQuotientMap.of_surjective_continuous ?_ d.continuous
    intro x
    rcases G.cover x with ⟨i, rfl⟩|⟨e, t, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨e, t⟩, rfl⟩
  have base (z i) (hz : d z = G.point i) : u z = p i := by
    rcases z with j|⟨e, t⟩
    · exact congrArg p (G.pinj hz)
    rcases G.away e t i hz with rfl|rfl
    · exact (zero e).trans (congrArg p (G.pinj ((G.zero e).symm.trans hz)))
    · exact (one e).trans (congrArg p (G.pinj ((G.one e).symm.trans hz)))
  have factor : Function.FactorsThrough u d := by
    intro z w he
    by_cases h : ∃ i, d z = G.point i
    · obtain ⟨i, hi⟩ := h
      exact (base z i hi).trans (base w i (he.symm.trans hi)).symm
    rcases z with i|⟨e, s⟩
    · exact (h ⟨i, rfl⟩).elim
    rcases w with j|⟨f, t⟩
    · exact (h ⟨j, he⟩).elim
    have hs0 : s ≠ 0 := by rintro rfl; exact h ⟨_, G.zero e⟩
    have hs1 : s ≠ 1 := by rintro rfl; exact h ⟨_, G.one e⟩
    obtain ⟨rfl, rfl⟩ := G.disj e f s t hs0 hs1 he
    rfl
  exact ⟨hd.lift u factor, fun i => DFunLike.congr_fun (hd.lift_comp u factor) (.inl i),
    fun e t => DFunLike.congr_fun (hd.lift_comp u factor) (.inr ⟨e, t⟩)⟩

end WhiteheadDirect.GraphSpace
