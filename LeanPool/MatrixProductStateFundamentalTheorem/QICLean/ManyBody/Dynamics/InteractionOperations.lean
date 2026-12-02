/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.ManyBody.Dynamics.Interaction
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Interactions from placed operators

Placing a family of local operators along injections gives a supported
interaction. A constant family gives the translates of one operator.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

section OfPlaceAlong

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Type*} [Fintype W]
  {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}

/-- **Operators placed along injections.** For injections `wᵢ : W ↪ V` and operators `hᵢ` on the
configurations of the sites `W`, the interaction whose term with index `i` is `hᵢ` placed along
`wᵢ`: it acts as `hᵢ` on the image `wᵢ(W)`, the site `u` of `W` carried to `wᵢ u`. On the open
chain, the windows of `k` consecutive sites starting at each position, with a term that varies
with the position, give the parent Hamiltonian with open boundary terms. -/
noncomputable def Interaction.ofPlaceAlong (w : ι → W ↪ V) (h : ι → Matrix (W → α) (W → α) ℂ) :
    Interaction (fun _ : V ↦ α) (fun i ↦ Finset.univ.map (w i)) where
  term i := placeAlong (X := fun _ ↦ α) (w i) (h i)
  mem i := placeAlong_mem_supportedOperators (X := fun _ ↦ α) (w i) (h i)

/-- **The translates of one operator.** For an operator `h` on the configurations of the sites
`W` and injections `wᵢ : W ↪ V`, the term with index `i` is `h` placed along `wᵢ`. Schuch,
Pérez-García and Cirac, arXiv:1010.3732, `sec:phases-definition-no-sym`, lines 407–427, for the
translates of a nearest-neighbour term on a ring. -/
noncomputable abbrev Interaction.translates (w : ι → W ↪ V) (h : Matrix (W → α) (W → α) ℂ) :
    Interaction (fun _ : V ↦ α) (fun i ↦ Finset.univ.map (w i)) :=
  Interaction.ofPlaceAlong w fun _ ↦ h

namespace Interaction

variable (w : ι → W ↪ V) (h : ι → Matrix (W → α) (W → α) ℂ)

/-- The term with index `i` is `hᵢ` placed along `wᵢ`. -/
@[simp]
theorem ofPlaceAlong_term (i : ι) :
    (ofPlaceAlong w h).term i = placeAlong (X := fun _ ↦ α) (w i) (h i) :=
  rfl

/-- The Hamiltonian is the sum `∑ᵢ` of the operators `hᵢ` placed along `wᵢ`. -/
theorem hamiltonian_ofPlaceAlong [Fintype ι] :
    (ofPlaceAlong w h).hamiltonian = ∑ i, placeAlong (X := fun _ ↦ α) (w i) (h i) :=
  rfl

variable [DecidableEq W] in
/-- The placed operators have at most the norms of the operators. -/
theorem norm_ofPlaceAlong_term_le (i : ι) : ‖(ofPlaceAlong w h).term i‖ ≤ ‖h i‖ :=
  norm_placeAlong_le (X := fun _ ↦ α) (w i) (h i)

variable {h}

/-- Placed Hermitian operators are Hermitian. -/
theorem isHermitian_ofPlaceAlong_term (hh : ∀ i, (h i).IsHermitian) (i : ι) :
    ((ofPlaceAlong w h).term i).IsHermitian :=
  isHermitian_placeAlong (X := fun _ ↦ α) (w i) (hh i)

/-- Placed positive operators are positive. -/
theorem ofPlaceAlong_term_nonneg (hh : ∀ i, 0 ≤ h i) (i : ι) : 0 ≤ (ofPlaceAlong w h).term i :=
  (posSemidef_placeAlong (X := fun _ ↦ α) (w i) (nonneg_iff_posSemidef.mp (hh i))).nonneg

/-- Placed operators bounded by the identity are bounded by the identity. -/
theorem ofPlaceAlong_term_le_one (hh : ∀ i, h i ≤ 1) (i : ι) : (ofPlaceAlong w h).term i ≤ 1 := by
  rw [ofPlaceAlong_term, ← placeAlong_one (X := fun _ ↦ α) (w i)]
  exact placeAlong_le_placeAlong (X := fun _ ↦ α) (w i) (hh i)

end Interaction

end OfPlaceAlong

end ManyBody
