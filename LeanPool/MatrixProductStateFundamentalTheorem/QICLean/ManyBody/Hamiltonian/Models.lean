/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.ManyBody.Dynamics.InteractionOperations
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Interactions on a ring or open chain

This file constructs finite-chain Hamiltonians by summing translates of a local
interaction. On a ring, a term acts in the cyclic window starting at each site.
On an open chain, the translates range over the windows that fit in the chain.
-/

@[expose] public section

open scoped Matrix

namespace ManyBody

/-! ### Translation-invariant interactions on the ring -/

section Ring

open Fin.CommRing

variable {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **The translation-invariant interaction on the ring** of `N` sites of one operator `h` on
`k` consecutive sites: for `k ≤ N` its term with index `i` is `h` placed on the window of `k`
consecutive sites starting at `i` (`ManyBody.Interaction.translationInvariant_term_of_le`), and
for `k > N`, when the window does not fit in the ring, every term vanishes. The term with index
`i` is supported on the sites `i + j`, `j < k`, which for `k ≤ N` form that window
(`ManyBody.map_ringWindow`) and for `k = 2` the bond `{i, i + 1}`
(`ManyBody.image_range_two_add`). Schuch, Pérez-García and Cirac, arXiv:1010.3732,
`sec:phases-definition-no-sym`, lines 407–427. -/
noncomputable def Interaction.translationInvariant (N : ℕ) [NeZero N]
    (h : Matrix (Fin k → α) (Fin k → α) ℂ) :
    Interaction (fun _ : Fin N ↦ α)
      (fun i ↦ (Finset.range k).image fun j : ℕ ↦ i + (j : Fin N)) where
  term i := if hk : k ≤ N then placeAlong (X := fun _ ↦ α) (ringWindow hk i) h else 0
  mem i := by
    by_cases hk : k ≤ N
    · rw [dite_eq_left hk, ← map_ringWindow hk]
      exact placeAlong_mem_supportedOperators (X := fun _ ↦ α) _ h
    · rw [dite_eq_right hk]
      exact zero_mem _

variable {N : ℕ} [NeZero N] (h : Matrix (Fin k → α) (Fin k → α) ℂ)

namespace Interaction

/-- For `k ≤ N`, the term with index `i` is `h` placed on the window starting at `i`. -/
theorem translationInvariant_term_of_le (hk : k ≤ N) (i : Fin N) :
    (translationInvariant N h).term i = placeAlong (X := fun _ ↦ α) (ringWindow hk i) h :=
  dite_eq_left hk

/-- For `k > N`, every term vanishes. -/
theorem translationInvariant_term_of_not_le (hk : ¬ k ≤ N) (i : Fin N) :
    (translationInvariant N h).term i = 0 :=
  dite_eq_right hk

/-- For `k ≤ N`, the Hamiltonian is the sum of the placements of `h` on the windows of `k`
consecutive sites. -/
theorem hamiltonian_translationInvariant_of_le (hk : k ≤ N) :
    (translationInvariant N h).hamiltonian =
      ∑ i, placeAlong (X := fun _ ↦ α) (ringWindow hk i) h :=
  Finset.sum_congr rfl fun i _ ↦ translationInvariant_term_of_le h hk i

/-- For `k > N`, the Hamiltonian vanishes. -/
theorem hamiltonian_translationInvariant_of_not_le (hk : ¬ k ≤ N) :
    (translationInvariant N h).hamiltonian = 0 :=
  Finset.sum_eq_zero fun i _ ↦ translationInvariant_term_of_not_le h hk i

variable {h} in
/-- A property of operators that holds for zero and for `h` placed on every window of `k ≤ N`
consecutive sites holds for every term. -/
theorem forall_translationInvariant_term {P : Matrix (Fin N → α) (Fin N → α) ℂ → Prop}
    (h0 : P 0) (hP : ∀ (hk : k ≤ N) i, P (placeAlong (X := fun _ ↦ α) (ringWindow hk i) h))
    (i : Fin N) : P ((translationInvariant N h).term i) := by
  by_cases hk : k ≤ N
  · rw [translationInvariant_term_of_le h hk]
    exact hP hk i
  · rw [translationInvariant_term_of_not_le h hk]
    exact h0

open scoped Matrix.Norms.L2Operator in
/-- Every term has at most the norm of `h`. -/
theorem norm_translationInvariant_term_le (i : Fin N) :
    ‖(translationInvariant N h).term i‖ ≤ ‖h‖ :=
  forall_translationInvariant_term (P := fun M ↦ ‖M‖ ≤ ‖h‖) (norm_zero.trans_le (norm_nonneg h))
    (fun hk i ↦ norm_placeAlong_le (X := fun _ ↦ α) (ringWindow hk i) h) i

variable {h}

/-- The terms of a Hermitian operator are Hermitian. -/
theorem isHermitian_translationInvariant_term (hh : h.IsHermitian) (i : Fin N) :
    ((translationInvariant N h).term i).IsHermitian :=
  forall_translationInvariant_term Matrix.isHermitian_zero
    (fun hk i ↦ isHermitian_placeAlong (X := fun _ ↦ α) (ringWindow hk i) hh) i

open scoped MatrixOrder ComplexOrder in
/-- The terms of a positive operator are positive. -/
theorem translationInvariant_term_nonneg (hh : 0 ≤ h) (i : Fin N) :
    0 ≤ (translationInvariant N h).term i :=
  forall_translationInvariant_term le_rfl (fun hk i ↦
    (posSemidef_placeAlong (X := fun _ ↦ α) (ringWindow hk i)
      (Matrix.nonneg_iff_posSemidef.mp hh)).nonneg) i

open scoped MatrixOrder ComplexOrder in
/-- The terms of an operator bounded by the identity are bounded by the identity. -/
theorem translationInvariant_term_le_one (hh : h ≤ 1) (i : Fin N) :
    (translationInvariant N h).term i ≤ 1 :=
  forall_translationInvariant_term (P := fun M ↦ M ≤ 1) zero_le_one (fun hk i ↦ by
    rw [← placeAlong_one (X := fun _ ↦ α) (ringWindow hk i)]
    exact placeAlong_le_placeAlong (X := fun _ ↦ α) (ringWindow hk i) hh) i

variable (h)

/-- **Rotating the terms.** Conjugating the term with index `i` by the rotation `j ↦ j + 1` of
the ring gives the term with index `i + 1`. -/
theorem translationInvariant_term_add_one (i : Fin N) :
    (translationInvariant N h).term (i + 1) =
      sitePermOp (finRotate N) * (translationInvariant N h).term i *
        (sitePermOp (finRotate N))ᴴ := by
  by_cases hk : k ≤ N
  · simp only [translationInvariant_term_of_le h hk, sitePermOp_mul_placeAlong_mul_conjTranspose,
      ringWindow_trans_finRotate]
  · simp only [translationInvariant_term_of_not_le h hk, Matrix.mul_zero, Matrix.zero_mul]

/-- **Translation invariance.** The Hamiltonian of a translation-invariant interaction on the ring
commutes with the rotation of the ring: conjugating it by the rotation leaves it unchanged. -/
theorem sitePermOp_finRotate_mul_hamiltonian_translationInvariant :
    sitePermOp (finRotate N) * (translationInvariant N h).hamiltonian *
        (sitePermOp (finRotate N))ᴴ = (translationInvariant N h).hamiltonian := by
  simp only [hamiltonian, Finset.mul_sum, Finset.sum_mul,
    ← Interaction.translationInvariant_term_add_one]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl

end Interaction

end Ring

/-! ### Translates on the open chain -/

section Chain

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The translates on the open chain** of `N` sites of one operator `h` on `k` consecutive
sites: its term with index `i`, for the positions `i = 0, …, N - k`, is `h` placed on the window
of `k` consecutive sites starting at `i`, the interval `[i, i + k)` (`ManyBody.map_chainWindow`).
Its Hamiltonian is the open-boundary Hamiltonian `∑_{i ≤ N - k} hᵢ,ᵢ₊ₖ₋₁` of one local term.
LVV, arXiv:1307.5143v1, `algo53.tex`, lines 209–211. -/
noncomputable abbrev Interaction.chainTranslates (k N : ℕ)
    (h : Matrix (Fin k → α) (Fin k → α) ℂ) :
    Interaction (fun _ : Fin N ↦ α) (fun i : Fin (N + 1 - k) ↦
      Finset.univ.map (chainWindow (N := N) (k := k) i.val (by omega))) :=
  Interaction.translates (fun i : Fin (N + 1 - k) ↦
    chainWindow (N := N) (k := k) i.val (by omega)) h

/-- **The open-boundary Hamiltonian as a sum over positions.** The Hamiltonian of the translates
on the open chain is `∑_{i < N + 1 - k} h_{[i, i + k)}`, a sum over the natural numbers below
`N + 1 - k`, for each of which the window `[i, i + k)` fits in the chain. -/
theorem Interaction.hamiltonian_chainTranslates_eq_sum_range (k N : ℕ)
    (h : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (chainTranslates k N h).hamiltonian = ∑ i ∈ Finset.range (N + 1 - k),
      if hi : i + k ≤ N then placeAlong (X := fun _ ↦ α) (chainWindow i hi) h else 0 := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left (by omega : (i : ℕ) + k ≤ N)]
  rfl

end Chain

end ManyBody
