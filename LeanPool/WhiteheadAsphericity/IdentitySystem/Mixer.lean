/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.AllRows

/-!
The mixer on dart coordinates. In each summand the two halves correspond
to the exponents +1 and -1, independently of the orientation of the disk.
-/
@[expose] public section

noncomputable section
namespace IdentitySystem.Fixed
open Matrix OAI.KervaireIncidenceCurrent OAI.KervaireFixed OAI.KervaireUnitaryHomotopy
open scoped Matrix.Norms.L2Operator

variable {ι D : Type} [DecidableEq ι] [Fintype ι] [Fintype D] [DecidableEq D]
  {E K L : ι → Type}
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- The self-adjoint exchange matrix with a block and its adjoint in opposite corners. -/
def exchange {T : Type} (P : Mat T) : Mat (T ⊕ T) := fromBlocks 0 P (star P) 0

lemma exchange_star {T : Type} (P : Mat T) : star (exchange P) = exchange P := by
  simp [exchange, star_eq_conjTranspose, fromBlocks_conjTranspose]

lemma exchange_sq {T : Type} [Fintype T] [DecidableEq T] (P : unitary (Mat T)) :
    exchange P.val * exchange P.val = 1 := by
  simp only [exchange, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
  rw [P.property.2, P.property.1]
  exact fromBlocks_one

/-- The disjoint union of the two copies of each block, indexed by their common row. -/
abbrev Doubled (E : ι → Type) := Σ i, E i ⊕ E i

/-- Assemble the exchange blocks and reindex them by the prescribed coordinates. -/
def mixer (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) : Mat D :=
  Matrix.reindex e e (blockDiagonal' fun i => exchange (P i).val)

omit [Fintype D] [DecidableEq D] [Fintype ι] in
lemma mixer_star (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    star (mixer e P) = mixer e P := by
  unfold mixer
  rw [star_eq_conjTranspose, conjTranspose_reindex, blockDiagonal'_conjTranspose]
  exact congrArg (fun M => Matrix.reindex e e (blockDiagonal' M))
    (funext fun i => exchange_star (P i).val)

omit [Fintype ι] in
lemma mixer_sq [Finite ι] (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    mixer e P * mixer e P = 1 := by
  let := Fintype.ofFinite ι
  let f := reindexAlgEquiv ℂ ℂ e
  let B := blockDiagonal' fun i => exchange (P i).val
  change f B * f B = 1
  rw [← map_mul]
  have h : B * B = 1 := by
    unfold B
    rw [← blockDiagonal'_mul]
    exact (congrArg blockDiagonal' (funext fun i => exchange_sq (P i))).trans blockDiagonal'_one
  rw [h, map_one]

omit [Fintype ι] in
lemma mixer_unitary [Finite ι] (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    mixer e P ∈ unitary (Mat D) := by
  rw [Unitary.mem_iff, mixer_star, mixer_sq]
  exact ⟨rfl, rfl⟩

omit [DecidableEq D] in
/-- Reindexing the two factors does not change the dimension of their product's
fixed space. The second factor goes from the positive to the negative half. -/
theorem mixer_fixedDim (e : Doubled E ≃ D) (P Y : ∀ i, unitary (Mat (E i))) :
    fixedDim (mixer e P * Matrix.reindex e e
      (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) =
      fixedDim (blockDiagonal' (fun i => bothSigns (P i) (Y i))) := by
  classical
  let f := reindexAlgEquiv ℂ ℂ e
  change fixedDim (f (blockDiagonal' (fun i => exchange (P i).val)) *
    f (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) = _
  rw [← map_mul, ← blockDiagonal'_mul]
  exact fixedDim_reindex e (blockDiagonal' (fun i => bothSigns (P i) (Y i)))

/-- The coordinate type of a block before taking its two signed copies. -/
abbrev Half (K L : ι → Type) (i : ι) := K i ⊕ PairSize L i

omit [DecidableEq D] in
/-- Apply the simultaneous theorem once and transfer its bound to all darts. -/
theorem fixed_on_darts (e : Doubled (Half K L) ≃ D)
    (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (Half K L i))) :
    ∃ X : unitary (Inputs K), 2 * (∑ j, Fintype.card (K j)) ≤
      fixedDim (mixer e (mixUnitary X U) * Matrix.reindex e e
        (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) := by
  classical
  obtain ⟨X, hX⟩ := fixed_lower_bound_all U Y
  exact ⟨X, by rw [mixer_fixedDim]; exact hX⟩

end IdentitySystem.Fixed
