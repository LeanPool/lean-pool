/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRoseLoop
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceAttach

/-!
# Realizing words on a one-vertex graph

The usual graph attachment supplies all the cells. Its identification
of the lower skeleton preserves the parametrization of each edge.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

private def GraphSpace.bouquet {L : Type} [Finite L]
    (G : GraphSpace.{u} Unit L (fun _ => ()))
    {X : Type u} [TopologicalSpace X] [T2Space X] (h : G.space ≃ₜ X) :
    Rose.Bouquet L (h (G.point ())) where
  edge l := ⟨⟨h ∘ G.path l, h.continuous.comp (G.path l).continuous⟩,
    congrArg h (G.zero l), congrArg h (G.one l)⟩
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun l =>
        h.continuous.comp (G.path l).continuous⟩)
    intro x
    obtain ⟨y, rfl⟩ := h.surjective x
    rcases G.cover y with ⟨⟨⟩, rfl⟩|⟨l, t, rfl⟩
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr ⟨l, t⟩, rfl⟩
  away l t e := G.away l t () (h.injective e)
  disjoint l k s t ne e := G.disj l k s t
    (by rintro rfl; exact ne (congrArg h (G.zero l)))
    (by rintro rfl; exact ne (congrArg h (G.one l))) (h.injective e)

open WordRose in
theorem wordRose {J L : Type} [Finite J] [Finite L] (w : J → List (L × Bool))
    (ne : ∀ j, w j ≠ []) : Nonempty (WordRose.{u} J L w) := by
  obtain ⟨G⟩ := graphSpace.{u} (fun _ : L × Bool => ())
  obtain ⟨p, hp⟩ := paths (G.bouquet (Homeomorph.refl _)) w ne
  obtain ⟨A⟩ := G.attachDisks (rim p)
  let q (j : J) := (p j).map A.base.continuous
  refine ⟨⟨A.stage, A.finite, A.disks, _, G.bouquet A.base, q, ?_, ?_, ?_⟩⟩
  · intro j s
    let z : Period.S := ⟨_, rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact congrArg Subtype.val ((A.attach j z).trans
      (congrArg A.base (newRim_bottom (strip p) (closed p) j s z rfl)))
  · intro j s r side
    let z : Period.S := ⟨_, rimSlide_mem s r (side.imp_right fun h => h.imp_right Or.inl)⟩
    exact congrArg Subtype.val ((A.attach j z).trans (congrArg A.base
      ((newRim_sides (strip p) (closed p) j s r z rfl side).trans (p j).source)))
  · exact fun j l u v hw t s ht => congrArg A.base (hp j l u v hw t s ht)

end WhiteheadDirect
