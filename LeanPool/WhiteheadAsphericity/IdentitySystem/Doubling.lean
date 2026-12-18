/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Simultaneous
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.FixedSpaces

/-!
For the passage back to a diagram, a row acts on the coordinates for both
letter signs. First put the fixed vectors into disjoint coordinate blocks.
Then apply the one-block doubling lemma before summing the dimensions.
-/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open Matrix OAI.KervaireFixed

section
variable [DecidableEq ι] {D : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

omit [∀ i, DecidableEq (D i)] in
private lemma mulVec_sigma (M : ∀ i, Mat (D i)) (x : ∀ i, D i → ℂ) (i : ι) (d : D i) :
    (blockDiagonal' M).mulVec (fun y => x y.1 y.2) ⟨i, d⟩ = (M i).mulVec (x i) d := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact Finset.sum_eq_zero fun k _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]

omit [∀ i, DecidableEq (D i)] in
theorem fixedDim_sum_le (M : ∀ i, Mat (D i)) :
    ∑ i, fixedDim (M i) ≤ fixedDim (blockDiagonal' M) := by
  let f : (∀ i, fixedSpace (M i)) →ₗ[ℂ] fixedSpace (blockDiagonal' M) :=
    { toFun := fun x => ⟨fun y => (x y.1).val y.2, by
        rw [mem_fixedSpace]
        funext ⟨i, d⟩
        exact (mulVec_sigma M (fun j => (x j).val) i d).trans
          (congrFun ((mem_fixedSpace _ _).mp (x i).property) d)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun i => Subtype.ext (funext fun d =>
      congrFun (congrArg Subtype.val he) ⟨i, d⟩)
  have he := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at he
  exact he

/-- The factor on both orientations of one variable. -/
def bothSigns {E : Type} [Fintype E] [DecidableEq E] (B Y : unitary (Mat E)) :
    Mat (E ⊕ E) :=
  fromBlocks 0 B.val (star B.val) 0 * fromBlocks 0 (star Y.val) Y.val 0

/-- Reassemble any collection of single-sign fixed-dimension bounds. -/
theorem sum_doubled (B Y : ∀ j, unitary (Mat (D j))) (k : ι → ℕ)
    (h : ∀ j, k j ≤ fixedDim ((B j).val * (Y j).val)) :
    2 * (∑ j, k j) ≤ fixedDim (blockDiagonal' (fun j => bothSigns (B j) (Y j))) := by
  rw [Finset.mul_sum]
  apply le_trans _ (fixedDim_sum_le (fun j => bothSigns (B j) (Y j)))
  exact Finset.sum_le_sum fun j _ =>
    (Nat.mul_le_mul_left 2 (h j)).trans (two_mul_fixedDim_le (B j) (Y j))

end

/-- The block diagonal unitary built from an input, its return map and the adjoint of the return
map. -/
def mixUnitary (X : unitary (Inputs K)) (U : ∀ i, UMap (Inputs K) (Mat (L i))) (j : ι) :
    unitary (Mat (K j ⊕ PairSize L j)) :=
  ⟨KervaireIncidenceCurrent.diag (X.val j)
     (KervaireIncidenceCurrent.diag (U j X.val) (star (U j X.val))),
   diag_unitary (eval_unitary X j) (diag_unitary ((U j).unitary X)
     (Unitary.star_mem_iff.mpr ((U j).unitary X)))⟩

/-- The global bound for a simultaneous choice, in coordinates grouped by variable. -/
theorem fixed_lower_bound [DecidableEq ι] [∀ i, Nonempty (K i)]
    (U : ∀ i, UMap (Inputs K) (Mat (L i))) (Y : ∀ j, unitary (Mat (K j ⊕ PairSize L j))) :
    ∃ X : unitary (Inputs K), 2 * (∑ j, Fintype.card (K j)) ≤
      fixedDim (blockDiagonal' (fun j => bothSigns (mixUnitary X U j) (Y j))) := by
  obtain ⟨X, hX⟩ := simultaneous_fixed_smooth U Y
  exact ⟨X, sum_doubled (mixUnitary X U) Y (fun j => Fintype.card (K j)) hX⟩

end IdentitySystem.Fixed
