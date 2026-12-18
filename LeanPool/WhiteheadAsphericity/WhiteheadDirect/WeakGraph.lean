/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphTriangulationData

/-!
# Graphs with the final topology on their intervals

No finiteness is required. Closed sets can be tested on the individual
paths, since the remaining cells are singletons.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {V E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Vertices and characteristic arcs in a space, with their prescribed endpoints and weak-topology
conditions. -/
structure WeakGraph (a b : E → V) (X : Type*) [TopologicalSpace X] where
  /-- The point assigned to each vertex. -/
  pt : V → X
  /-- The characteristic arc of each edge. -/
  arc : E → C(I,X)
  zero : ∀ e, arc e 0 = pt (a e)
  one : ∀ e, arc e 1 = pt (b e)
  pinj : Function.Injective pt
  away : ∀ e t i, arc e t = pt i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → arc e s = arc f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, x = pt i) ∨ ∃ e t, x = arc e t
  closed : ∀ A : Set X, (∀ e, IsClosed (arc e ⁻¹' A)) → IsClosed A

namespace WeakGraph

variable {a b : E → V} (G : WeakGraph a b X)

theorem glue (p : V → Y) (q : E → C(I, Y))
    (zero : ∀ e, q e 0 = p (a e)) (one : ∀ e, q e 1 = p (b e)) :
    ∃ f : C(X,Y), (∀ i, f (G.pt i) = p i) ∧ ∀ e t, f (G.arc e t) = q e t := by
  let d : V ⊕ E × I → X := Sum.elim G.pt fun z => G.arc z.1 z.2
  let u : V ⊕ E × I → Y := Sum.elim p fun z => q z.1 z.2
  have hd : Function.Surjective d := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨e,t⟩,rfl⟩
  have base (z i) (hz : d z = G.pt i) : u z = p i := by
    rcases z with j|⟨e,t⟩
    · exact congrArg p (G.pinj hz)
    rcases G.away e t i hz with rfl|rfl
    · exact (zero e).trans (congrArg p (G.pinj ((G.zero e).symm.trans hz)))
    · exact (one e).trans (congrArg p (G.pinj ((G.one e).symm.trans hz)))
  have factor : Function.FactorsThrough u d := by
    intro z w he
    by_cases h : ∃ i, d z = G.pt i
    · obtain ⟨i,hi⟩ := h
      exact (base z i hi).trans (base w i (he.symm.trans hi)).symm
    rcases z with i|⟨e,s⟩
    · exact (h ⟨i,rfl⟩).elim
    rcases w with j|⟨f,t⟩
    · exact (h ⟨j,he⟩).elim
    have hs0 : s ≠ 0 := by rintro rfl; exact h ⟨_,G.zero e⟩
    have hs1 : s ≠ 1 := by rintro rfl; exact h ⟨_,G.one e⟩
    obtain ⟨rfl,rfl⟩ := G.disj e f s t hs0 hs1 he
    rfl
  choose r hr using hd
  let f := u ∘ r
  have val (z) : f (d z) = u z := factor (hr _)
  have hc : Continuous f := by
    refine continuous_iff_isClosed.mpr fun S hs => G.closed _ fun e => ?_
    have he : G.arc e ⁻¹' (f ⁻¹' S) = q e ⁻¹' S := by
      ext t
      change f (d (.inr (e,t))) ∈ S ↔ u (.inr (e,t)) ∈ S
      rw [val]
    rw [he]
    exact hs.preimage (q e).continuous
  exact ⟨⟨f,hc⟩,fun i => val (.inl i),fun e t => val (.inr (e,t))⟩

theorem homeo (H : WeakGraph a b Y) :
    ∃ f : X ≃ₜ Y, (∀ i, f (G.pt i) = H.pt i) ∧ ∀ e t, f (G.arc e t) = H.arc e t := by
  obtain ⟨f,p,q⟩ := G.glue H.pt H.arc H.zero H.one
  obtain ⟨g,p',q'⟩ := H.glue G.pt G.arc G.zero G.one
  have l : Function.LeftInverse g f := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p,p']
    · rw [q,q']
  have r : Function.RightInverse g f := by
    intro y
    rcases H.cover y with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p',p]
    · rw [q',q]
  exact ⟨⟨⟨f,g,l,r⟩,f.continuous,g.continuous⟩,p,q⟩

end WeakGraph
end WhiteheadDirect
