/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialNormal
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapSlide
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphTriangulation
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelativeEquiv
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialInduced
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapModel

/-!
# Relative simplicial replacement of two-dimensional CW complexes

Triangulate the graph relative to the given subcomplex and slide each
attaching loop to an edge path. Keep the chosen graph vertices and the
private vertices of every retained disk. Their induced subcomplex has
the required homotopy type by restriction of the change of attachment.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u


namespace ReplaceCW

variable {F K L : Type u} {D : Simplices K L}

private theorem target (B : Stage.{u}) [ContractibleSpace B.ambient]
    (a : Attachment B.ambient F 2) (ha : RelativeAttach a B.carrier)
    (c : a.lower ≃ₜ D.Space) (keep : Set K)
    (mem : ∀ x : a.lower, x.val ∈ B.carrier ↔ ∀ k, c x ∈ D.star k → k ∈ keep)
    (P : CapPlan D F) (s : F → C(Period.S, D.Space))
    (H : ∀ j, (s j).Homotopy ((⟨c, c.continuous⟩ : C(a.lower, D.Space)).comp (Cells.attach a j)))
    (hs : ∀ j t z k, H j (t, z) ∈ D.star k → c (Cells.attach a j z) ∈ D.star k)
    (b : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ b.lower)
    (rim : ∀ j z, Cells.attach b j z = e (s j z))
    (low : ∀ x, (e x).val = P.base.map x)
    (support : ∀ j z i, b.chart j z ∈ P.shape.star i →
      (∃ k, i = P.old k ∧ ∃ t, s j t ∈ D.star k) ∨
      i = P.center j ∨ ∃ l, i = P.ring j l)
    (inner : ∀ j z, ‖z.val‖ < 1 → (b.chart j z ∈ P.shape.star (P.center j) ∨
      ∃ l, b.chart j z ∈ P.shape.star (P.ring j l))) :
    SimplicialTarget B := by
  let E : AttachEquiv a b :=
    { e := c.trans e
      slide j :=
        { toFun := fun p => e (H j p)
          continuous_toFun := e.continuous.comp (H j).continuous
          map_zero_left := fun z => (congrArg e ((H j).apply_zero z)).trans (rim j z).symm
          map_one_left := fun z => congrArg e ((H j).apply_one z) } }
  let good (j : F) := ∀ z, a.chart j z ∈ B.carrier
  let V : Set P.Vertex := {v | match v with
    | .inl k => k ∈ keep
    | .inr (.inl j) => good j
    | .inr (.inr l) => good l.1}
  obtain ⟨K', L', N, d, hd, image⟩ := P.shape.induced V
  have old (x : D.Space) : (e x).val ∈ range d.map ↔ ∀ k, x ∈ D.star k → k ∈ keep := by
    rw [low, image]
    constructor
    · intro h k hk
      apply h (P.base.vertex k)
      change 0 < (P.base.map x).val (P.base.vertex k)
      rw [P.base.map_val, P.base.on_vertex]
      exact hk
    · intro h i hi
      obtain ⟨k, rfl⟩ : i ∈ range P.base.vertex :=
        by_contra fun hn => ne_of_gt hi (P.base.outside _ _ hn)
      change 0 < (P.base.map x).val (P.base.vertex k) at hi
      rw [P.base.map_val, P.base.on_vertex] at hi
      exact h k hi
  have onGraph (x : a.lower) : x.val ∈ B.carrier ↔ (E.e x).val ∈ range d.map :=
    (mem x).trans (old (c x)).symm
  have moves (j : F) (hj : good j) (t : I) (z : Period.S) (k : K)
      (hk : H j (t, z) ∈ D.star k) : k ∈ keep :=
    (mem (Cells.attach a j z)).mp (hj _) k (hs j t z k hk)
  have disks (j : F) (hj : good j) (z : Disk 2) : b.chart j z ∈ range d.map := by
    apply (image _).mpr
    intro i hi
    rcases support j z i hi with ⟨k, rfl, t, ht⟩|rfl|⟨l, rfl⟩
    · apply moves j hj 0 t k
      rwa [(H j).apply_zero]
    · exact hj
    · exact hj
  have back (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) (hm : b.chart j z ∈ range d.map) :
      good j := by
    rcases inner j z hz with hc|⟨l, hl⟩
    · exact (image _).mp hm _ hc
    · exact (image _).mp hm _ hl
  obtain ⟨f, g, hfg⟩ := E.relative (B := range d.map) ha disks (fun x => (onGraph x).mp)
    (fun y hy => (onGraph (E.e.symm y)).mpr (by rwa [E.e.apply_symm_apply]))
    (fun j hj t z => (old _).mpr (moves j hj t z)) back
  let d' := hd.isEmbedding.toHomeomorph
  let u := (⟨d'.symm, d'.symm.continuous⟩ : C(range d.map, N.Space)).comp f
  let v := g.comp (⟨d', d'.continuous⟩ : C(N.Space, range d.map))
  refine ⟨K', L', P.Vertex, P.Tiles, N, P.shape, E.equiv.symm.contractibleSpace, ⟨d⟩, u, v, ?_⟩
  have equiv : v.comp u = g.comp f :=
    ContinuousMap.ext fun x => congrArg g (d'.apply_symm_apply (f x))
  rwa [equiv]

end ReplaceCW

/-- The subcomplex itself can be infinite. Compactness is needed only
when passing from the replacement to a finite nerve. -/
theorem simplicialTargetOfSubcomplexOfContractible (B : Stage.{u}) (h :
  IsSubcomplexOfContractible B) :
    SimplicialTarget B := by
  obtain ⟨X, _, _, _, _, hd, S, rfl⟩ := h
  let a := actualAttachment 2 hd
  let R : Set (EdgeMap.graph X) := {x | x.val ∈ (S : Set X)}
  obtain ⟨G⟩ := graphTriangulation R (RelativeAttach.edge S)
  let c : a.lower ≃ₜ G.D.Space := G.e
  let r (j : Cell (X := X) 2) :=
    (⟨c, c.continuous⟩ : C(a.lower, G.D.Space)).comp (Cells.attach a j)
  obtain ⟨P, s, H, formula, hs⟩ := capSlide r
  obtain ⟨b, e, rim, low, support, inner⟩ := P.model s formula
  let : ContractibleSpace (subspaceStage hd S).ambient := (inferInstance : ContractibleSpace X)
  exact ReplaceCW.target (subspaceStage hd S) a (RelativeAttach.actual hd S)
    c G.keep G.mem P s H hs b e rim low support inner

end WhiteheadDirect
