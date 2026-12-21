/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallGasReconstruction

/-! # Cubic Small Gas Law -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Read the distinct native small contour species from a good realistic syndrome. -/
def goodSyndromeToTorusSmallGas (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (s : TorusGoodSyndrome N ell) : TorusSmallGas N ell := by
  classical
  let C := torusAllComponents N s.val.val
  let e : ↥C → TorusSmallSpec N ell := fun U =>
    ⟨U.val,
      torusComponent_is_smallSpecies N ell hEll _ s.val.property s.property _ U.property⟩
  refine ⟨C.attach.image e, ?_⟩
  intro a ha b hb hne
  obtain ⟨A, _, rfl⟩ := mem_image.mp ha
  obtain ⟨B, _, rfl⟩ := mem_image.mp hb
  exact
    torusAllComponents_nonconflicting N s.val.val _ A.property _ B.property
      (fun he => hne (congrArg e (Subtype.ext he)))

theorem goodSyndrome_to_torusSmallGas_support (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N) (s : TorusGoodSyndrome N ell) :
    (goodSyndromeToTorusSmallGas N ell hEll s).val.image Subtype.val =
      torusAllComponents N s.val.val :=
  by
  classical
  change
    ((torusAllComponents N s.val.val).attach.image
            (fun U =>
              (⟨U.val,
                  torusComponent_is_smallSpecies N ell hEll _ s.val.property s.property _
                    U.property⟩ :
                TorusSmallSpec N ell))).image
        Subtype.val =
      _
  rw [Finset.image_image]
  exact Finset.attach_image_val

/-- Exact law-level coordinate change for the selected no-wrapping finite torus. -/
def goodSyndromeSmallGasEquiv (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N) :
    TorusGoodSyndrome N ell ≃ TorusSmallGas N ell
    where
  toFun := goodSyndromeToTorusSmallGas N ell hEll
  invFun := torusSmallGasToGoodSyndrome N ell
  left_inv
    s := by
    apply Subtype.ext
    apply Subtype.ext
    change
      torusTypedBitmap N
          (((goodSyndromeToTorusSmallGas N ell hEll s).val.image Subtype.val).biUnion id) =
        _
    rw [goodSyndrome_to_torusSmallGas_support, torusAllComponents_union,
      torusTypedBitmap_eq_of_active]
  right_inv
    F := by
    apply Subtype.ext
    apply (Finset.image_injective Subtype.val_injective)
    rw [goodSyndrome_to_torusSmallGas_support]
    exact torusSmallGas_components_eq N ell F

/-- Total violation mass is exactly the sum of the individual masses of the
non-touching components of a good syndrome. -/
theorem goodSyndrome_smallGas_mass (N : ℕ) [NeZero N] (ell : ℕ) (F : TorusSmallGas N ell) :
    torusSyndromeMass N (torusSmallGasToGoodSyndrome N ell F).val.val =
      ∑ U ∈ F.val, U.val.card :=
  by
  classical
  let V := F.val.image Subtype.val
  have hDisj : (V : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint :=
    by
    intro A hA B hB hAB
    exact
      torusContourConflict_disjoint N (torusSmallGas_allowed_support N ell F A hA B hB hAB)
  change torusSyndromeMass N (torusTypedBitmap N (V.biUnion id)) = _
  rw [torusBitmap_union_mass N V hDisj]
  exact
    sum_image (f := fun U : Finset (TypedTorusCheck N) => U.card) Subtype.val_injective.injOn

/-- Exact partition-function identity for the conditioned finite syndrome gas.
It is the genuine product of activities with a hard exclusion, not independent
occupation of compatible objects. -/
theorem goodSyndrome_smallGas_partition (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (u : ℝ) :
    (∑ s : TorusGoodSyndrome N ell, u ^ torusSyndromeMass N s.val.val) =
      ∑ F : TorusSmallGas N ell, ∏ U ∈ F.val, u ^ U.val.card :=
  by
  classical
  let e := (goodSyndromeSmallGasEquiv N ell hEll).symm
  rw [← Fintype.sum_equiv e (fun F => u ^ torusSyndromeMass N (e F).val.val) _ (fun _ => rfl)]
  apply sum_congr rfl
  intro F _
  change
    u ^ torusSyndromeMass N (torusSmallGasToGoodSyndrome N ell F).val.val =
      ∏ U ∈ F.val, u ^ U.val.card
  rw [goodSyndrome_smallGas_mass, prod_pow_eq_pow_sum]

/-- The exact good torus syndrome atom equals the exact product-activity atom
after the hard-core conditioning. -/
theorem goodSyndrome_smallGas_law (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (u : ℝ) (F : TorusSmallGas N ell) :
    u ^ torusSyndromeMass N (torusSmallGasToGoodSyndrome N ell F).val.val /
        (∑ s : TorusGoodSyndrome N ell, u ^ torusSyndromeMass N s.val.val) =
      (∏ U ∈ F.val, u ^ U.val.card) /
        (∑ E : TorusSmallGas N ell, ∏ U ∈ E.val, u ^ U.val.card) :=
  by
  rw [goodSyndrome_smallGas_partition N ell hEll, goodSyndrome_smallGas_mass,
    prod_pow_eq_pow_sum]

/-- The selected syndrome partition equals the full finite hard-core gas
partition, with exactly zero mass on forbidden collections. -/
theorem goodSyndrome_nativeGas_partition (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (u : ℝ) :
    (∑ s : TorusGoodSyndrome N ell, u ^ torusSyndromeMass N s.val.val) =
      gasPartition
        (pairAllowed (fun a b : TorusSmallSpec N ell => torusContourConflict N a.val b.val))
        (fun U => u ^ U.val.card) :=
  by
  classical
  let Allowed :=
    pairAllowed (fun a b : TorusSmallSpec N ell => torusContourConflict N a.val b.val)
  let w := gasWeight Allowed (fun U => u ^ U.val.card)
  have hh := Fintype.sum_subtype_add_sum_subtype Allowed w
  have he :
    (∑ F : TorusSmallGas N ell, w F.val) =
      ∑ F : TorusSmallGas N ell, ∏ U ∈ F.val, u ^ U.val.card :=
    by
    apply sum_congr rfl
    intro F _
    exact ite_eq_left F.property
  have hz : ∑ F : { x // ¬Allowed x }, w F.val = 0 := by
    exact sum_eq_zero fun F _ => ite_eq_right F.property
  change
    (∑ F : TorusSmallGas N ell, w F.val) + (∑ F : { x // ¬Allowed x }, w F.val) =
      gasPartition Allowed (fun U => u ^ U.val.card) at hh
  rw [he, hz, add_zero] at hh
  exact (goodSyndrome_smallGas_partition N ell hEll u).trans hh

/-- The exact conditional good-syndrome law is the hard-core finite gas law on
these native species. This closes the finite identification; the selected
infinite thermal limit is a separate theorem. -/
theorem goodSyndrome_nativeGas_law (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (u : ℝ) (F : TorusSmallGas N ell) :
    u ^ torusSyndromeMass N (torusSmallGasToGoodSyndrome N ell F).val.val /
        (∑ s : TorusGoodSyndrome N ell, u ^ torusSyndromeMass N s.val.val) =
      gasMass
        (pairAllowed (fun a b : TorusSmallSpec N ell => torusContourConflict N a.val b.val))
        (fun U => u ^ U.val.card) F.val :=
  by
  classical
  rw [goodSyndrome_nativeGas_partition N ell hEll, goodSyndrome_smallGas_mass, ←
    prod_pow_eq_pow_sum]
  unfold gasMass gasWeight
  rw [ite_eq_left F.property]

end
end U1.Chi
