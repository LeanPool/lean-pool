/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Blocks
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Product

/-!
# Simultaneous fixed spaces

Each auxiliary unitary may use every unknown matrix. In the block version
an occurrence type records repetitions, and may be empty. All the fixed-space
bounds use the same tuple of unitary matrices.
-/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]



/-- Smooth unitary-valued auxiliary maps are allowed to depend on the whole
tuple, including their own row. -/
theorem simultaneous_fixed_smooth [∀ i, Nonempty (K i)]
    (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (K i ⊕ PairSize L i))) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤ Module.finrank ℂ
      (LinearMap.ker ((diag (X.val j) (diag (U j X.val) (star (U j X.val))) *
        (Y j).val).mulVecLin - LinearMap.id)) := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨1, fun j => isEmptyElim j⟩
  | inr hn => exact fixed_of_incidence U Y hits_identity

/-- The basis of the auxiliary block of row j is a disjoint union of
the coordinates of the matrices selected by that row. -/
abbrev Copies (K : ι → Type) {A : ι → Type} (row : ∀ j, A j → ι) (j : ι) :=
  Σ a : A j, K (row j a)

omit [Fintype ι] in
/-- The paired-block specialization of the simultaneous fixed-space argument
in Theorem 2 of *Nonsingular systems of equations over arbitrary groups*.
Each row selects a finite list of input blocks, with repetitions allowed.
One tuple of unitaries gives the fixed-space bound in every row. -/
theorem simultaneous_fixed [Finite ι] [∀ i, Nonempty (K i)]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (row : ∀ j, A j → ι)
    (Y : ∀ j, unitary (Mat (K j ⊕ PairSize (Copies K row) j))) :
    ∃ X : ∀ i, unitary (Mat (K i)), ∀ j,
      let U := Matrix.blockDiagonal' (fun a : A j => (X (row j a)).val)
      Fintype.card (K j) ≤ Module.finrank ℂ
        (LinearMap.ker ((diag (X j).val (diag U (star U)) *
          (Y j).val).mulVecLin - LinearMap.id)) := by
  let := Fintype.ofFinite ι
  obtain ⟨X, hX⟩ := simultaneous_fixed_smooth (K := K) (L := Copies K row)
    (fun j => repeatBlocks K (row j)) Y
  exact ⟨fun i => ⟨X.val i, eval_unitary X i⟩, hX⟩

end IdentitySystem.Fixed
