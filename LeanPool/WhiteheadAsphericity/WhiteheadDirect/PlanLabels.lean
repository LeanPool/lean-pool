/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceGlue
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRose

/-!
# Mapping a realized graph to a signed bouquet

All vertices map to the common bouquet point. The label of the positive
edge determines its image, and consistency gives the pointwise formula
for the opposite traversal.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Plan
universe u

variable {V E L J R K : Type} (W : Plan V E L J R K)

theorem word_nonempty (j : J) : W.word j ≠ [] := by
  obtain ⟨p, hp⟩ := W.cycle.nonempty j
  exact List.ne_nil_of_mem (List.mem_map.mpr ⟨p, (W.cycle.mem j p).mpr hp, rfl⟩)

theorem word_interval (B : WordRose.{u} J L W.word) (j : J) (p : R)
    (u v : List R) (hw : W.w j = u ++ p :: v) (t s : I)
    (ht : (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    B.loop j s = B.b.edge (W.start p).1
      (if (W.start p).2 then t else unitInterval.symm t) := by
  refine B.interval j (W.start p) (u.map W.start) (v.map W.start) ?_ t s ?_
  · rw [word, hw, List.map_append, List.map_cons]
  · rwa [word, List.length_map, List.length_map]

theorem graph_labels [Finite V] [Finite E] [Nonempty V]
    (G : GraphSpace.{u} V E W.vertex) (B : WordRose.{u} J L W.word) :
    ∃ f : C(G.space, B.disks.lower), Function.Surjective f ∧ (∀ i, f (G.point i) = B.pt) ∧
      ∀ a t, f (W.walk G a t) =
        B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t) := by
  let p (e : E) := WordRose.directed B.b (W.label (e, true))
  obtain ⟨f, pt, edge⟩ := G.glue (fun _ => B.pt) (fun e => (p e).toContinuousMap)
    (fun e => (p e).source) (fun e => (p e).target)
  have read (a : E × Bool) (t : I) : f (W.walk G a t) =
      B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t) := by
    rcases a with ⟨e, _|_⟩
    · change f (G.path e (unitInterval.symm t)) =
        B.b.edge (W.label (e, false)).1
          (if (W.label (e, false)).2 then t else unitInterval.symm t)
      have inv : W.label (e, false) = ((W.label (e, true)).1, !(W.label (e, true)).2) :=
        W.consistent e true
      refine (edge e _).trans ((WordRose.directed_apply B.b _ _).trans ?_)
      rw [inv]
      cases (W.label (e, true)).2 <;> simp
    · exact (edge e t).trans (WordRose.directed_apply B.b _ t)
  refine ⟨f, ?_, pt, read⟩
  intro y
  obtain ⟨_|⟨l, t⟩, rfl⟩ := B.b.quotient.surjective y
  · exact ⟨_, pt (Classical.arbitrary V)⟩
  · obtain ⟨e, rfl⟩ := W.onto l
    let a : E × Bool := (e, true)
    change ∃ x, f x = B.b.edge (W.label a).1 t
    by_cases h : (W.label a).2 = true
    · exact ⟨W.walk G a t, by rw [read, ite_eq_left h]⟩
    · exact ⟨W.walk G a (unitInterval.symm t), by rw [read, ite_eq_right h, unitInterval.symm_symm]⟩

end WhiteheadDirect.Plan
