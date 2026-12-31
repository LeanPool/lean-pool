/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegStruct.SourceTreeCount
public import LeanPool.WaveTurbulence.Foundations.RegStruct.CrossingSupport

/-! # Actual completely paired sub-couples from decoded pair blocks -/

public section
namespace WaveTurbulence.Reg
open TTree Finset

/-- At an actual rooted subtree, the local leaf addresses are precisely the leaves below its
root. -/
theorem leafAddresses_subtree_iff {w : ℕ} {tree : Fin w → TTree} (a : GNode tree)
    (u : TTree) (hu : Comb.subtree (tree a.val.1) a.val.2 = some u) (ℓ : GLeaf tree) :
    ℓ.val ∈ leafAddresses u a.val ↔ ℓ ∈ a.leavesBelow := by
  rw [GNode.leavesBelow,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,GNode.IsDesc]
  constructor
  · intro h
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
    have hj := congrArg (fun z : Fin w × Path => z.1) he
    have hp := congrArg (fun z : Fin w × Path => z.2) he
    exact ⟨hj,⟨p,hp⟩⟩
  · rintro ⟨hj,p,hp⟩
    apply Finset.mem_image.mpr
    have hv : a.val.2 ++ p ∈ (tree a.val.1).leaves := by
      rw [hp,hj]
      exact ℓ.property
    exact ⟨p,(Comb.subtree_leaves_iff hu p).mpr hv,Prod.ext hj hp⟩

/-- A literal pair block is closed under the ambient decoded pairing. -/
theorem pairEndpoints_partner_mem (Q : RegCpl) (G : Garden 2) (hG : Q.Decodes G)
    (P : List ((Fin 2 × Path) × (Fin 2 × Path))) (hP : ∀ p ∈ P, p ∈ Q.raw.2)
    (ℓ : GLeaf G.tree) (hℓ : ℓ.val ∈ pairEndpoints P) : (G.pair ℓ).val ∈ pairEndpoints P := by
  obtain ⟨p,hp,he⟩ := (mem_pairEndpoints_iff P ℓ.val).mp hℓ
  have hactual := hG.2.2.2 ℓ
  rcases he with he | he
  · have hc : (ℓ.val,p.2) ∈ symmPairs Q.raw.2 := by
      rw [he]
      exact (mem_symmPairs_iff _ _).mpr (Or.inl (hP p hp))
    rw [decodedPair_functional Q hactual hc]
    exact (mem_pairEndpoints_iff P p.2).mpr ⟨p,hp,Or.inr rfl⟩
  · have hc : (ℓ.val,p.1) ∈ symmPairs Q.raw.2 := by
      rw [he]
      exact (mem_symmPairs_iff _ _).mpr (Or.inr (hP p hp))
    rw [decodedPair_functional Q hactual hc]
    exact (mem_pairEndpoints_iff P p.1).mpr ⟨p,hp,Or.inl rfl⟩

/-- Actual extraction and a literal included code-pair block produce a genuine sub-couple.
This helper is a finite-pairing statement; each structural use must supply the
extraction equations and the actual inclusion from its constructor. -/
theorem subCouple_of_decoded_block (Q C : RegCpl) (G : Garden 2) (hG : Q.Decodes G)
    (a b : GNode G.tree)
    (ha : Comb.subtree (G.tree a.val.1) a.val.2 = some C.trees.1)
    (hb : Comb.subtree (G.tree b.val.1) b.val.2 = some C.trees.2)
    (hP : ∀ p ∈ C.pairsAt a.val b.val, p ∈ Q.raw.2) : Comb.IsSubCouple G a b := by
  have hcover : ∀ ℓ : GLeaf G.tree,
      ℓ ∈ a.leavesBelow ∪ b.leavesBelow ↔ ℓ.val ∈ pairEndpoints (C.pairsAt a.val b.val) := by
    intro ℓ
    rw [← couple_leafAddresses C a.val b.val]
    simp only [Finset.mem_union,leafAddresses_subtree_iff a _ ha ℓ,leafAddresses_subtree_iff b _ hb
      ℓ]
  intro ℓ hℓ
  constructor
  · intro he
    have hm := (G.pair_eq_iff ℓ).mp he
    exact hm (hG.1.1 ℓ)
  · exact (hcover (G.pair ℓ)).mpr
      (pairEndpoints_partner_mem Q G hG _ hP ℓ ((hcover ℓ).mp hℓ))

end WaveTurbulence.Reg
