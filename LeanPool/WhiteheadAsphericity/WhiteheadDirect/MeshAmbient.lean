/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshGroup
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshEmbedding
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshDescend
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PrismCover

/-!
# An ambient presentation from an open cover

No cellular homology or presentation theorem is required. Flat edge
labels become vertex potentials by lifting through discrete coverings.
An arbitrary integer function on the faces is a cocycle by the dimension
bound. The prism calculation and descent solve its coboundary equation.
The same proof allows an infinite contractible ambient space.
-/
@[expose] public section

open Set Topology
namespace WhiteheadDirect.Mesh
universe u

variable {X J : Type*} [TopologicalSpace X]

/-- The local connectivity and overlap conditions on the open cover used to present the ambient
fundamental group. -/
structure Cover (V : J → Set X) : Prop where
  op : ∀ i, IsOpen (V i)
  cov : ∀ x, ∃ i, x ∈ V i
  simple : ∀ i, SimplyConnectedSpace (V i)
  conn : ∀ i j, IsPreconnected (V i ∩ V j)
  two : OrderThree V

variable [LinearOrder J] [LocallyPathConnectedSpace X] [ContractibleSpace X] {V : J → Set X}

theorem Cover.weights (m : Cover V) (w : F V → ℤ) :
    ∃ d : E V → ℤ, ∀ j, -d (ac V j) + (d (bc V j) + d (ab V j)) = w j := by
  obtain ⟨c, hc, l, r, t⟩ := alternating V m.two w
  have h : Cocycle V c := ⟨l, r, t⟩
  obtain ⟨P, φ, d, vo, vc, sub, law⟩ := h.refined m.op m.cov
  obtain ⟨e, he⟩ := h.descend m.op m.simple m.conn P vo vc φ sub d law
  refine ⟨fun i => e i.val.1 i.val.2, fun j => ?_⟩
  obtain ⟨x, ⟨hi, hj⟩, hk⟩ := j.property.2.2
  rw [← hc]
  simp only [ab, bc, ac]
  linarith [he _ _ _ x hi hj hk]

theorem Cover.presentation {Y : Type*} {K : Type} [LinearOrder K]
    {J : Type u} [LinearOrder J] {V : J → Set X} (m : Cover V)
    (U : K → Set Y) (f : K → J) (mono : StrictMono f)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (f i)) :
    Ambient.{u} (Nerve.relation U) := by
  have conn (i : J) : IsConnected (V i) := by
    let := m.simple i
    exact isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨v, _⟩ := m.cov (Classical.arbitrary X)
  obtain ⟨p, hp, triv⟩ := paths V m.op m.cov conn v
  exact ambient U V f mono refines p hp triv m.weights

end WhiteheadDirect.Mesh
