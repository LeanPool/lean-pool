/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicRankConnectivity

/-! # Contract a distinguished edge by identifying its endpoints

The image vertex type omits the head only for a non-loop. All edge indices
are retained in the intermediate network; the actual minor deletes the
distinguished index. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Representatives of the endpoint identification. -/
abbrev Network.ContractVertex (G : Network V E) (e : E) :=
  {v : V // v ≠ G.head e ∨ v = G.tail e}

variable [DecidableEq V]

/-- Collapse the head onto the tail. For a loop this is the identity on values. -/
def Network.contractVertex (G : Network V E) (e : E) (v : V) : G.ContractVertex e :=
  if h : v = G.head e then ⟨G.tail e,Or.inr rfl⟩ else ⟨v,Or.inl h⟩

theorem Network.contractVertex_val (G : Network V E) (e : E) (v : V) :
    (G.contractVertex e v).val = if v = G.head e then G.tail e else v := by
  by_cases h : v = G.head e <;> simp [Network.contractVertex,h]

@[simp] theorem Network.contractVertex_tail (G : Network V E) (e : E) :
    (G.contractVertex e (G.tail e)).val = G.tail e := by
  rw [G.contractVertex_val]
  split <;> rfl

@[simp] theorem Network.contractVertex_head (G : Network V E) (e : E) :
    (G.contractVertex e (G.head e)).val = G.tail e := by
  rw [G.contractVertex_val,ite_eq_left rfl]

theorem Network.contractVertex_endpoints (G : Network V E) (e : E) :
    G.contractVertex e (G.tail e) = G.contractVertex e (G.head e) := by
  apply Subtype.ext
  simp

@[simp] theorem Network.contractVertex_coe (G : Network V E) (e : E)
    (v : G.ContractVertex e) : G.contractVertex e v.val = v := by
  apply Subtype.ext
  rw [G.contractVertex_val]
  rcases v.property with h | h
  · rw [ite_eq_right h]
  · rw [h]
    split <;> rfl

theorem Network.contractVertex_surjective (G : Network V E) (e : E) :
    Function.Surjective (G.contractVertex e) := fun v => ⟨v.val,G.contractVertex_coe e v⟩

/-- The vertex identification retaining all original edge labels. -/
def Network.contractNetwork (G : Network V E) (e : E) : Network (G.ContractVertex e) E where
  tail f := G.contractVertex e (G.tail f)
  head f := G.contractVertex e (G.head f)

theorem Network.contractNetwork_loop (G : Network V E) (e : E) :
    (G.contractNetwork e).tail e = (G.contractNetwork e).head e :=
  G.contractVertex_endpoints e

variable [DecidableEq E]

/-- The actual one-edge minor. A contracted loop is simply deleted. -/
def Network.contractEdge [Fintype E] (G : Network V E) (e : E) :
    Network (G.ContractVertex e) ↥(Finset.univ.erase e : Finset E) :=
  (G.contractNetwork e).restrictEdges (Finset.univ.erase e)

theorem Network.reaches_contractVertex (G : Network V E) (S : Finset E) (e : E) (v : V) :
    (G.restrictEdges (insert e S)).Reaches v (G.contractVertex e v).val := by
  rw [G.contractVertex_val]
  by_cases h : v = G.head e
  · rw [ite_eq_left h,h]
    exact Relation.ReflTransGen.single (Or.inr ⟨⟨e,Finset.mem_insert_self _ _⟩,rfl,rfl⟩)
  · rw [ite_eq_right h]
    exact Relation.ReflTransGen.refl

/-- Paths descend under the identification, with the distinguished edge
replaced by the reflexive path. -/
theorem Network.reaches_contract_of_reaches (G : Network V E) (S : Finset E)
    (e : E) {a b : V} (h : (G.restrictEdges (insert e S)).Reaches a b) :
    ((G.contractNetwork e).restrictEdges S).Reaches
      (G.contractVertex e a) (G.contractVertex e b) := by
  change Relation.ReflTransGen (G.restrictEdges (insert e S)).Adj a b at h
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro x y hxy _ ih
  have hf (f : E) (hm : f ∈ insert e S) :
      ((G.contractNetwork e).restrictEdges S).Reaches
        (G.contractVertex e (G.tail f)) (G.contractVertex e (G.head f)) := by
    rcases Finset.mem_insert.mp hm with rfl | hs
    · rw [G.contractVertex_endpoints]
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl ⟨⟨f,hs⟩,rfl,rfl⟩)
  rcases hxy with ⟨f,ht,hh⟩ | ⟨f,ht,hh⟩
  · have hp := hf f.val f.property
    change G.tail f.val = x at ht
    change G.head f.val = y at hh
    rw [ht,hh] at hp
    exact hp.trans ih
  · have hp := hf f.val f.property
    change G.tail f.val = y at ht
    change G.head f.val = x at hh
    rw [ht,hh] at hp
    exact (((G.contractNetwork e).restrictEdges S).reaches_reverse_path hp).trans ih

/-- Paths lift between representatives, using the contracted edge wherever needed. -/
theorem Network.reaches_of_contract_reaches (G : Network V E) (S : Finset E)
    (e : E) {a b : G.ContractVertex e}
    (h : ((G.contractNetwork e).restrictEdges S).Reaches a b) :
    (G.restrictEdges (insert e S)).Reaches a.val b.val := by
  let K := G.restrictEdges (insert e S)
  change Relation.ReflTransGen ((G.contractNetwork e).restrictEdges S).Adj a b at h
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro x y hxy _ ih
  have hf (f : ↥S) : K.Reaches
      (G.contractVertex e (G.tail f.val)).val (G.contractVertex e (G.head f.val)).val := by
    have h1 := K.reaches_reverse_path (G.reaches_contractVertex S e (G.tail f.val))
    have h2 : K.Reaches (G.tail f.val) (G.head f.val) :=
      Relation.ReflTransGen.single (Or.inl ⟨⟨f.val,Finset.mem_insert_of_mem f.property⟩,rfl,rfl⟩)
    exact h1.trans (h2.trans (G.reaches_contractVertex S e (G.head f.val)))
  rcases hxy with ⟨f,ht,hh⟩ | ⟨f,ht,hh⟩
  · have hp := hf f
    change G.contractVertex e (G.tail f.val) = x at ht
    change G.contractVertex e (G.head f.val) = y at hh
    rw [ht,hh] at hp
    exact hp.trans ih
  · have hp := hf f
    change G.contractVertex e (G.tail f.val) = y at ht
    change G.contractVertex e (G.head f.val) = x at hh
    rw [ht,hh] at hp
    exact (K.reaches_reverse_path hp).trans ih

theorem Network.contract_reaches_iff (G : Network V E) (S : Finset E) (e : E)
    (a b : V) :
    ((G.contractNetwork e).restrictEdges S).Reaches
      (G.contractVertex e a) (G.contractVertex e b) ↔
    (G.restrictEdges (insert e S)).Reaches a b := by
  constructor
  · intro h
    exact (G.reaches_contractVertex S e a).trans
      ((G.reaches_of_contract_reaches S e h).trans
        ((G.restrictEdges (insert e S)).reaches_reverse_path (G.reaches_contractVertex S e b)))
  · exact G.reaches_contract_of_reaches S e

end Theorie.Reseaux
