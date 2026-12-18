/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRoseData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordCycle
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimSlide

/-!
# Polygon data before finite numbering

The geometry uses arbitrary finite index types. Source disks have a
separate index K so a new family of disks can be distinguished from
the original ones without transporting their characteristic maps.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

variable {V E L J R K : Type}

/-- The incidence and word data needed to build a finite two-complex map from a diagram. -/
structure Plan (V E L J R K : Type) where
  /-- The vertex at the selected end of an edge. -/
  vertex : E × Bool → V
  /-- The oriented generator associated with an edge flag. -/
  label : E × Bool → L × Bool
  /-- The signed generator read at an occurrence position. -/
  start : R → L × Bool
  /-- The edge flag used by an occurrence in the specified disk copy. -/
  ends : R → ℕ → E × Bool
  /-- Identify the relator type containing an occurrence. -/
  owner : R → J
  /-- The multiplicity of the relator type among the attaching disks. -/
  k : J → ℕ
  /-- Index each disk by its relator type and copy number. -/
  face : (Σ j, Fin (k j)) ≃ K
  /-- The occurrence list for each cyclic boundary word. -/
  w : J → List R
  /-- The cyclic successor structure of the occurrence lists. -/
  cycle : WordCycle w owner
  nodup : ∀ j, (w j).Nodup
  pos : ∀ j, 0 < k j
  consistent : ∀ e b, label (e, !b) = ((label (e, b)).1, !(label (e, b)).2)
  reads : ∀ p t, t < k (owner p) → label (ends p t) = start p
  joins : ∀ p t, t < k (owner p) →
    vertex (reverseEnd (ends p t)) = vertex (ends (cycle.next p) t)
  onto : Function.Surjective (fun e => (label (e, true)).1)

namespace Plan
variable (W : Plan V E L J R K)

/-- Read the signed generator labels along the occurrence list. -/
def word (j : J) := (W.w j).map W.start

/-- Traverse the characteristic path in the direction of its flag. -/
def walk (G : GraphSpace.{u} V E W.vertex) (a : E × Bool) (t : I) :=
  G.path a.1 (if a.2 then t else unitInterval.symm t)

/-- A realized source, target and continuous map for the chosen plan. -/
structure Space where
  /-- The graph realization of the source incidence data. -/
  G : GraphSpace.{u} V E W.vertex
  /-- The boundary loop used to attach each source disk. -/
  r : K → C(Period.S, G.space)
  /-- The finite CW stage obtained by attaching the disks to the source graph. -/
  A : G.Attached r
  /-- The target bouquet with the relator words attached as disks. -/
  B : WordRose.{u} J L W.word
  /-- The continuous map from the constructed source to the target. -/
  f : C(A.stage.carrier, B.stage.carrier)
  onto : Function.Surjective f
  edge : ∀ a t, f (A.base (W.walk G a t)).val =
    (B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t)).val
  disk : ∀ j z, f (A.disks.chart (W.face j) z) = B.disks.chart j.1 z
  bottom : ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    A.disks.chart (W.face ⟨j, k⟩) (Rose.square s 0) = (A.base (W.walk G (W.ends p k.val) t)).val
  sides : ∀ i s t, s = 0 ∨ s = 1 ∨ t = 1 →
    A.disks.chart i (Rose.square s t) = A.disks.chart i (Rose.square 0 0)

end Plan
end WhiteheadDirect
