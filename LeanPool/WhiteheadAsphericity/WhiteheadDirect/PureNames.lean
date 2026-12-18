/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PolygonGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortIndices

/-!
# Splitting the names when no edge needs two copies

Give the fresh name to precisely the edges required by the complementary
positions. The vanishing mixed count guarantees this choice works for
every lift. Surjectivity onto the old bouquet also accounts for letters
that have no occurrence on any disk.
-/

@[expose] public section

open Finset Topology CyclicTowers.Topology
open scoped unitInterval
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

/-- If the source has an edge, every target letter labels a source edge.
The preimage of a midpoint lies on an edge, since any vertex is incident
to an edge in this connected graph. -/
theorem Polygon.letters_onto {m : Model.{u}} (P : Polygon m) (e : Fin m.edges) :
    Function.Surjective (fun a => m.X.letter (m.X.label (a, true))) := by
  intro l
  let b := P.tgt.marking.b
  let r : I := ⟨1/2, by constructor <;> norm_num⟩
  have away : b.edge l r ≠ P.tgt.marking.pt := by
    intro he
    rcases b.away l r he with h|h <;>
      have hh := congrArg Subtype.val h <;> norm_num [r] at hh
  obtain ⟨x, hx⟩ := P.graphMap_onto (b.edge l r)
  have hits : ∃ (a : m.End) (t : I), x.val = m.walk P.src.edge a t := by
    rcases EdgeMap.cover x with ⟨v, hv⟩|⟨g, t, hg⟩
    · let : CWComplex.Finite (Set.univ : Set m.src.carrier) := finite_internal _ m.sf
      let := m.sc
      obtain ⟨g, d, hd⟩ := EdgeMap.vertex_incident (X := m.src.carrier)
        m.src.dim (P.src.edge e) v
      obtain ⟨a, rfl⟩ := P.src.edge.surjective g
      exact ⟨(a, d), 0, (congrArg Subtype.val hv).trans hd.symm⟩
    · obtain ⟨a, rfl⟩ := P.src.edge.surjective g
      exact ⟨(a, true), t, congrArg Subtype.val hg⟩
  obtain ⟨a, t, ht⟩ := hits
  have he := congrArg Subtype.val hx
  rw [P.graphMap_val, ht, P.src.reads, P.signed] at he
  exact ⟨a.1, (m.edge_letter a).trans
    (b.disjoint l _ r _ away (Subtype.ext he.symm)).1.symm⟩

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.positions))

/-- Discard the eliminated occurrences of the chosen letter and retain every other label. -/
def rename (p : Fin m.positions) : Option (Fin m.letters) :=
  if p ∈ m.X.occ (m.X.letter i) \ H then none else some (m.X.letter (m.W.start p))

theorem rename_getD (p : Fin m.positions) :
    (m.rename i H p).getD (m.X.letter i) = m.X.letter (m.W.start p) := by
  unfold rename
  split
  · rename_i hp
    exact ((m.W.occurs _ _).mp (mem_sdiff.mp hp).1).symm
  · rfl

theorem needsName_of_lift (p : Fin m.positions) (hp : p ∈ H)
    (ho : p ∈ m.X.occ (m.X.letter i)) (t : ℕ) (ht : t < m.X.k (m.X.owner p)) :
    NeedsName m.X i H (m.disks.endAt p t).1 := by
  rcases m.X.same_or_opposite ((m.W.occurs _ _).mp ho).symm with h|h
  · subst i
    exact ⟨(m.disks.endAt p t).2, m.disks.labels p t ht, p, hp,
      (m.disks.flags_start _ _).mpr ⟨t, ht, rfl⟩⟩
  · subst i
    exact ⟨!(m.disks.endAt p t).2, m.disks.label_end p t ht, p, hp,
      (m.disks.flags_end _ _).mpr ⟨t, ht, rfl⟩⟩

theorem pureNames (P : m.Polygon) (sub : H ⊆ m.X.occ (m.X.letter i))
    (early : H.Nonempty) (late : (m.X.occ (m.X.letter i) \ H).Nonempty)
    (pure : (mixedEdges m.X i H).card = 0) :
    ∃ name : Fin m.edges → Option (Fin m.letters), Function.Surjective name ∧
      (∀ e, (name e).getD (m.X.letter i) = m.X.letter (m.X.label (e, true))) ∧
      (∀ p t, t < m.X.k (m.X.owner p) → name (m.disks.endAt p t).1 = m.rename i H p) := by
  classical
  let L := m.X.occ (m.X.letter i) \ H
  let name (e : Fin m.edges) :=
    if NeedsName m.X i L e then none else some (m.X.letter (m.X.label (e, true)))
  have orig (e : Fin m.edges) (he : NeedsName m.X i L e) :
      m.X.letter (m.X.label (e, true)) = m.X.letter i := by
    obtain ⟨d, hd, _⟩ := he
    exact (m.edge_letter (e, d)).trans (congrArg m.X.letter hd)
  have reads (p : Fin m.positions) (t : ℕ) (ht : t < m.X.k (m.X.owner p)) :
      name (m.disks.endAt p t).1 = m.rename i H p := by
    let e := (m.disks.endAt p t).1
    have eq : m.X.letter (m.X.label (e, true)) = m.X.letter (m.W.start p) :=
      (m.edge_letter _).trans (congrArg m.X.letter (m.disks.labels p t ht))
    have iff : NeedsName m.X i L e ↔ p ∈ L := by
      constructor
      · intro he
        have ho := (m.W.occurs _ p).mpr (eq.symm.trans (orig e he))
        refine mem_sdiff.mpr ⟨ho, fun hp => ?_⟩
        have hmem := (mem_mixedEdges m.X m.disks.consistent i H e).mpr
          ⟨m.needsName_of_lift i H p hp ho t ht, he⟩
        exact (card_pos.mpr ⟨e, hmem⟩).ne' pure
      · intro hp
        exact m.needsName_of_lift i L p hp (mem_sdiff.mp hp).1 t ht
    change name e = _
    exact if_congr iff rfl (congrArg some eq)
  refine ⟨name, ?_, ?_, reads⟩
  · obtain ⟨p, hp⟩ := early
    obtain ⟨q, hq⟩ := late
    rintro (_|a)
    · exact ⟨_, (reads q 0 (m.pos _)).trans (ite_eq_left hq)⟩
    · by_cases ha : a = m.X.letter i
      · have out : p ∉ L := fun h => (mem_sdiff.mp h).2 hp
        refine ⟨_, (reads p 0 (m.pos _)).trans ?_⟩
        rw [rename, ite_eq_right out, (m.W.occurs _ p).mp (sub hp), ha]
      · obtain ⟨e, he⟩ := P.letters_onto (m.disks.endAt p 0).1 a
        have hn : ¬ NeedsName m.X i L e := fun h => ha (he.symm.trans (orig e h))
        exact ⟨e, (ite_eq_right hn).trans (congrArg some he)⟩
  · intro e
    unfold name
    split
    · rename_i he
      exact (orig e he).symm
    · rfl

end WhiteheadDirect.Model
