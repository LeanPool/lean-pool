/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport

/-!
# Hole tip `infra_14_4_zero_system`

Corollary 14.4 (aec.tex 5352): "On zero axes the only active piece is a basis of the whole point
geometry." A pointed model with a basis `Q` of its point geometry is a pointed geometric system
on zero axes whose one vertex is the model and whose one piece is `Q`.
- note: INTERPRETATION (Dec 15): the model carries the fixed diagram ∆ (aec.tex 4017), the root
  diagram of the system.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_4_zero_system (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (M : PointedModel K D) (Q : Set M.M.carrier)
    (hQ : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F)
    (hspan : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q)
    (hMd : D.HasDiagram M.M M.copy) :
    ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
      X.vertex Finset.univ = M.M ∧
      HEq (PX.copy Finset.univ) M.copy ∧
      ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
        X.pieceRank ∅ hs = #Q := by
  have hM : K.Mem M.M := K.strong_mem_cod M.copy M.copy_strong
  have hlow : ∀ t : Finset (Fin 0),
      {y : M.M.carrier | ∃ s, ∃ hs : s ∈ ({∅} : Set (Finset (Fin 0))), ∃ hst : s ⊆ t, ∃ z,
        z ∈ Q ∧ (Language.Embedding.refl K.τ M.M.carrier) z = y} = Q := by
    intro t
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact hz
    · intro hy; exact ⟨∅, rfl, Finset.empty_subset t, y, hy, rfl⟩
  let X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0))) :=
    { admissible := Admissible.nil
      level := Model.card M.M
      vertex := fun _ => M.M
      inK := fun _ => hM
      le := fun _ => Language.Embedding.refl K.τ M.M.carrier
      le_strong := fun _ => K.strong_refl M.M hM
      le_refl := fun _ => rfl
      le_trans := fun _ _ => by ext; rfl
      indep := fun _ => pointIndep D M.M M.copy
      inP := fun _ => {x | InPointSet D M.M M.copy x}
      piece := fun _ _ => Q
      pieceRank := fun _ _ => #Q
      piece_card := fun _ _ => rfl
      span := fun t => by
        rw [hlow t]; exact hspan }
  let PX : X.IsPointed D :=
    { copy := fun _ => M.copy
      copy_strong := fun _ => M.copy_strong
      copy_delta := fun _ => M.hasDiagram
      root_diagram := hMd
      copy_comm := fun _ => by ext; rfl
      inP_eq := fun _ => rfl
      indep_eq := fun _ _ => Iff.rfl
      piece_disjoint := fun s hs t ht hst => (hst (hs.trans ht.symm)).elim
      piece_indep := fun F hF hFsub => hQ F hF (fun y hy => by
        obtain ⟨s, hs, z, hz, rfl⟩ := hFsub hy
        exact hz) }
  exact ⟨X, PX, rfl, HEq.rfl, fun _ => rfl⟩

end
end AEC
