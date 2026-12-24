/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import Mathlib.Data.Finset.Sort
import Mathlib.Probability.ConditionalProbability

/-!
# Increasing rows as finite sets

An increasing row is recovered by enumerating its set of sites in
order. In a finite rectangle this enumeration uses sites of the
interval subtype, so both directions preserve the spatial bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- An increasing tuple corresponds to its set of entries with prescribed cardinality. -/
noncomputable def tasepSortedRowEquiv (α : Type*) [LinearOrder α] (k : ℕ) :
    {f : Fin k → α // StrictMono f} ≃ {s : Finset α // s.card = k} where
  toFun f := ⟨Finset.univ.image f.val, by
    rw [Finset.card_image_of_injective _ f.property.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv f := by
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      f.property).symm
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ s.val s.property)

open Classical in
/-- Increasing triangular arrays correspond to a set of sites of size `n + 1` at each row. -/
noncomputable def arrayStrictRowsEquiv (N : ℕ) :
    {A : ParticleArray N // ∀ n, StrictMono (A n)} ≃
      ((n : Fin N) → {s : Finset ℤ // s.card = n.val + 1}) where
  toFun A n := tasepSortedRowEquiv ℤ (n.val + 1) ⟨A.val n, A.property n⟩
  invFun S := ⟨fun n => ((tasepSortedRowEquiv ℤ (n.val + 1)).symm (S n)).val,
    fun n => ((tasepSortedRowEquiv ℤ (n.val + 1)).symm (S n)).property⟩
  left_inv A := by
    apply Subtype.ext
    funext n
    exact congrArg Subtype.val ((tasepSortedRowEquiv ℤ (n.val + 1)).left_inv
      ⟨A.val n, A.property n⟩)
  right_inv S := by
    funext n
    exact (tasepSortedRowEquiv ℤ (n.val + 1)).right_inv (S n)

open Classical in
/-- In a rectangle, the site sets consist of points of the finite spatial interval. -/
noncomputable def arrayRectangleRowsEquiv (N : ℕ) (L U : ℤ) :
    {A : ParticleArray N // A ∈ rectangleArrays N L U ∧ ∀ n, StrictMono (A n)} ≃
      ((n : Fin N) → {s : Finset (↥(Finset.Icc L U)) // s.card = n.val + 1}) := by
  let row (A : {A : ParticleArray N // A ∈ rectangleArrays N L U ∧ ∀ n, StrictMono (A n)})
      (n : Fin N) : {f : Fin (n.val + 1) → ↥(Finset.Icc L U) // StrictMono f} :=
    ⟨fun i => ⟨A.val n i, Finset.mem_Icc.mpr ((mem_rectangleArrays.mp A.property.1) n i)⟩,
      A.property.2 n⟩
  let sorted (S : (n : Fin N) → {s : Finset (↥(Finset.Icc L U)) // s.card = n.val + 1})
      (n : Fin N) :=
    (tasepSortedRowEquiv (↥(Finset.Icc L U)) (n.val + 1)).symm (S n)
  refine
    { toFun := fun A n => tasepSortedRowEquiv (↥(Finset.Icc L U)) (n.val + 1) (row A n)
      invFun := fun S =>
        ⟨fun n i => ((sorted S n).val i).val,
          mem_rectangleArrays.mpr (fun n i => Finset.mem_Icc.mp ((sorted S n).val i).property),
          fun n => (sorted S n).property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro A
    apply Subtype.ext
    funext n i
    exact congrArg (fun f => (f.val i).val)
      ((tasepSortedRowEquiv (↥(Finset.Icc L U)) (n.val + 1)).left_inv (row A n))
  · intro S
    funext n
    exact (tasepSortedRowEquiv (↥(Finset.Icc L U)) (n.val + 1)).right_inv (S n)

open Classical in
theorem mem_arrayStrictRowsEquiv {N : ℕ}
    (A : {A : ParticleArray N // ∀ n, StrictMono (A n)}) (n : Fin N) (z : ℤ) :
    z ∈ (arrayStrictRowsEquiv N A n).val ↔ ∃ i, A.val n i = z := by
  change z ∈ Finset.univ.image (A.val n) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

open Classical in
theorem mem_arrayRectangleRowsEquiv {N : ℕ} {L U : ℤ}
    (A : {A : ParticleArray N // A ∈ rectangleArrays N L U ∧ ∀ n, StrictMono (A n)})
    (n : Fin N) (z : ↥(Finset.Icc L U)) :
    z ∈ (arrayRectangleRowsEquiv N L U A n).val ↔ ∃ i, A.val n i = z.val := by
  simp only [arrayRectangleRowsEquiv, tasepSortedRowEquiv, Equiv.coe_fn_mk,
    Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff]

end KPZDirectedLandscape.TASEP
