/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143PhysicalTargetData

/-!
Finite capped physical data identify the rooted host graph at a common known
finite order. A labelled copy of the first host supplies the target witness;
the accepted target-existence implication supplies a witness for the second
host, and their composition fixes the root.

The data remain the exact two physical-time quadrature right jets on the
selected finite recipe word lists at the declared sufficient cap/readout
cutoffs. The connected version derives the literal common collective recipe
from the finite moment prefix. Its inherited target facts retain literal
reversal, factorial Pair, BOTH Access orientations and the bounded Boolean
shell laws. No equality of target responses/counts or host isomorphism is a
premise of the final data-to-isomorphism theorems.

This is a same-order finite capped-data implication. Transfer from equality
of an uncapped ideal input-output functional to these finite right jets is
not established here: that requires domain/Dyson and differentiated vanishing
remainder control for the charge-changing quadratures. In particular this
file asserts no unknown-order, uncapped/global, sharp 3^R, noisy or practical
reconstruction theorem.
-/

@[expose] public section

noncomputable section
namespace AbPhLean.C143FinitePhysicalRootedIso

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualTargetWitness
open AbPhLean.C143ActualTargetCounting
open AbPhLean.C143PhysicalTargetData

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Relabel only the interior; the distinguished vertex remains `none`. -/
def labelledHost (G : SimpleGraph (Option V)) :
    SimpleGraph (Option (Fin (Fintype.card V))) :=
  G.comap (Equiv.optionCongr (Fintype.equivFin V).symm)

/-- The selected target is isomorphic to the first host by construction. -/
def labelledRootedIso (G : SimpleGraph (Option V)) :
    RootedIso (labelledHost G) G :=
  ⟨SimpleGraph.Iso.comap (Equiv.optionCongr (Fintype.equivFin V).symm) G, rfl⟩

/-- Compose the inverse of the explicit labelled copy with the target witness. -/
theorem rooted_iso_of_labelled_exists (G G' : SimpleGraph (Option V))
    (h : Nonempty (RootedIso (labelledHost G) G')) :
    Nonempty (RootedIso G G') := by
  obtain ⟨psi⟩ := h
  let phi := labelledRootedIso G
  have hroot : phi.val.symm none = none :=
    (Equiv.option_symm_apply_none_iff phi.val.toEquiv).mpr phi.property
  exact ⟨phi.val.symm.trans psi.val,
    (congrArg psi.val hroot).trans psi.property⟩

/-- A common collective recipe and its selected target's exact finite physical
data suffice. All target algebra/Pair/Access facts are supplied by the accepted
join; no desired count or response equality is assumed. -/
theorem physical_data_rooted_iso
    (G G' : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U) (S : Recipe)
    (hS : Recipe.eval G (J : ℂ) (U : ℂ) S = bWeight (fun _ : V => 1))
    (hS' : Recipe.eval G' (J : ℂ) (U : ℂ) S = bWeight (fun _ : V => 1))
    (hd : PhysicalRecipeDataEq G G' J U (targetPhiRecipe (labelledHost G) J U S)) :
    Nonempty (RootedIso G G') := by
  have hj := physical_target_data_join G G' (labelledHost G) J U hJ hU S hS hS' hd
  have he : Nonempty (RootedIso (labelledHost G) G') :=
    hj.2.2.2.2.2.mp ⟨labelledRootedIso G⟩
  exact rooted_iso_of_labelled_exists G G' he

/-- For connected hosts the finite moment prefix derives the SAME normalizer
and collective recipe before the selected finite target suffix is used. -/
theorem connected_physical_data_rooted_iso
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hm : ∀ k : Fin (Fintype.card V), PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val))
    (ht : PhysicalRecipeDataEq G G' J U
      (targetPhiRecipe (labelledHost G) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)))) :
    Nonempty (RootedIso G G') := by
  obtain ⟨_, S, _, _, hj⟩ := connected_physical_data_join G G' hG hG'
    (labelledHost G) J U hJ hU hm ht
  have he : Nonempty (RootedIso (labelledHost G) G') :=
    hj.2.2.2.2.2.mp ⟨labelledRootedIso G⟩
  exact rooted_iso_of_labelled_exists G G' he

/-- A family of labelled same-order target data permits the target copy to be
selected internally. This remains a finite capped-data conditional, with the
same finite moment prefix and known common positive couplings. -/
theorem connected_all_target_physical_data_rooted_iso
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hm : ∀ k : Fin (Fintype.card V), PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val))
    (ht : ∀ F : SimpleGraph (Option (Fin (Fintype.card V))),
      PhysicalRecipeDataEq G G' J U
        (targetPhiRecipe F J U
          (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)))) :
    Nonempty (RootedIso G G') :=
  connected_physical_data_rooted_iso G G' hG hG' J U hJ hU hm (ht (labelledHost G))

end AbPhLean.C143FinitePhysicalRootedIso
