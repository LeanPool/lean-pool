/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Subsets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Probability.ConditionalProbability

/-! Inside a balanced minor the optional points are indexed by their rank in each row. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The particle and triangular-array indices used in the rectangular encoding. -/
abbrev RectangleArrayIndex (N : ℕ) := Fin N ⊕ ((n : Fin N) × Fin (n.val + 1))

open Classical in
/-- The selected rectangle point associated with an array entry. -/
noncomputable def rectangleArrayPoint {N : ℕ} {L U : ℤ} (A : RectangleSortedArray N L U)
    (n : Fin N) (i : Fin (n.val + 1)) : ↥(rectangleSortedArrayEquiv N L U A).val :=
  let p : RectanglePoint N L U :=
    (n, ⟨A.val n i, Finset.mem_Icc.mpr (mem_rectangleArrays.mp A.property.1 n i)⟩)
  ⟨p, (mem_rectangleSortedArrayEquiv A p).mpr ⟨i, rfl⟩⟩

open Classical in
/-- Identify the coordinates of a sorted array with the index type of its forced minor. -/
noncomputable def rectangleArrayIndexEquiv {N : ℕ} {L U : ℤ} (A : RectangleSortedArray N L U) :
    RectangleArrayIndex N ≃ RectangleMinorIndex (rectangleSortedArrayEquiv N L U A).val :=
  (Equiv.refl _).sumCongr (Equiv.ofBijective
    (fun p => rectangleArrayPoint A p.fst p.snd) (by
      constructor
      · rintro ⟨n, i⟩ ⟨m, j⟩ h
        have hn : n = m := congrArg (fun p => p.val.1) h
        subst m
        have hij : A.val n i = A.val n j := congrArg (fun p => p.val.2.val) h
        exact congrArg (Sigma.mk n) ((A.property.2 n).injective hij)
      · intro p
        obtain ⟨i, hi⟩ := (mem_rectangleSortedArrayEquiv A p.val).mp p.property
        exact ⟨⟨p.val.1, i⟩, Subtype.ext (Prod.ext rfl (Subtype.ext hi))⟩))

open Classical in
/-- The restriction to sorted array coordinates of the finite ensemble matrix. -/
def rectangleArrayMatrix {N : ℕ} (g : ℤ → Fin N → ℝ) (A : ParticleArray N) :
    Matrix (RectangleArrayIndex N) (RectangleArrayIndex N) ℝ
  | .inl _, .inl _ => 0
  | .inl i, .inr ⟨n, _⟩ => if i = n then 1 else 0
  | .inr ⟨n, i⟩, .inl j => if n.val + 1 = N then g (A n i) j else 0
  | .inr ⟨n, i⟩, .inr ⟨m, j⟩ => -(if n.val + 1 = m.val ∧ A m j < A n i then 1 else 0)

open Classical in
theorem rectangle_array_matrix_det {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (A : RectangleSortedArray N L U) :
    (rectangleArrayMatrix g A.val).det =
      forcedMinor (rectangleL g) (rectangleSortedArrayEquiv N L U A).val := by
  rw [← rectangleMinorMatrix_det, ← Matrix.det_submatrix_equiv_self (rectangleArrayIndexEquiv A)]
  congr 1
  ext (i | ⟨n, i⟩) (j | ⟨m, j⟩) <;> rfl

end KPZDirectedLandscape.TASEP
