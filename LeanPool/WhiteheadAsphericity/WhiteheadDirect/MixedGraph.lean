/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphIndexSpace

/-!
# Projection and section for parallel copies of mixed edges

Forgetting the distinction between an edge and its copy is continuous
on the entire graph, as is inclusion via the originals. The interiors
of the copies are exactly the extra points outside this section.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace GraphSpace

theorem parallel {V E F : Type} [Finite V] [Finite E] [Finite F] {v : E × Bool → V}
    (G : GraphSpace.{u} V E v) (name : F → E)
    (D : GraphSpace.{u} V (E ⊕ F) (fun a => v (Sum.elim id name a.1, a.2))) :
    ∃ (q : C(D.space, G.space)) (s : C(G.space, D.space)),
      (∀ y, q (s y) = y) ∧
      (∀ e t, q (D.path e t) = G.path (Sum.elim id name e) t) ∧
      (∀ e t, s (G.path e t) = D.path (.inl e) t) ∧
      (∀ x, (∃ y, s y = x) ∨ ∃ e t, D.path (.inr e) t = x) ∧
      (∀ e t, t ≠ 0 → t ≠ 1 → ∀ y, D.path (.inr e) t ≠ s y) := by
  obtain ⟨q, qp, qe⟩ := D.glue G.point (fun a => G.path (Sum.elim id name a))
    (fun _ => G.zero _) (fun _ => G.one _)
  obtain ⟨s, sp, se⟩ := G.glue D.point (fun e => D.path (.inl e))
    (fun _ => D.zero _) (fun _ => D.one _)
  refine ⟨q, s, ?_, qe, se, ?_, ?_⟩
  · intro y
    rcases G.cover y with ⟨i, rfl⟩|⟨e, t, rfl⟩
    · rw [sp, qp]
    · rw [se, qe]
      rfl
  · intro x
    rcases D.cover x with ⟨i, rfl⟩|⟨e|f, t, rfl⟩
    · exact .inl ⟨_, sp i⟩
    · exact .inl ⟨_, se e t⟩
    · exact .inr ⟨f, t, rfl⟩
  · intro e t h0 h1 y he
    rcases G.cover y with ⟨i, rfl⟩|⟨f, u, rfl⟩
    · rw [sp] at he
      exact (D.away _ t i he).elim h0 h1
    · rw [se] at he
      cases (D.disj _ _ t u h0 h1 he).1

end GraphSpace

namespace Model.Polygon

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs) (H : Finset (Fin m.positions))
    (positive : 0 < (mixedEdges m.X i H).card)
    (S : (P.mixedPlan i H positive).Space.{u})

theorem mixedGraph :
    ∃ (q : C(S.G.space, EdgeMap.graph m.src.carrier))
      (s : C(EdgeMap.graph m.src.carrier, S.G.space)),
      (∀ y, q (s y) = y) ∧
      (∀ a t, q ((P.mixedPlan i H positive).walk S.G a t) =
        walkPoint P (m.forgetE i H a.1, a.2) t) ∧
      (∀ e t, s (EdgeMap.path (X := m.src.carrier) (P.src.edge e) t) = S.G.path (.inl e) t) ∧
      (∀ x, (∃ y, s y = x) ∨ ∃ e t, S.G.path (.inr e) t = x) ∧
      (∀ e t, t ≠ 0 → t ≠ 1 → ∀ y, S.G.path (.inr e) t ≠ s y) := by
  let G := (Relabel.graph P).toSpace m.sf
  obtain ⟨q, s, qs, qe, se, cov, away⟩ :=
    G.parallel (fun e : ↥(mixedEdges m.X i H) => e.val) S.G
  exact ⟨q, s, qs, fun a t => qe a.1 (if a.2 then t else unitInterval.symm t), se, cov, away⟩

end Model.Polygon
end WhiteheadDirect
