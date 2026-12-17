/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallGasGeometry

/-! # Cubic Small Gas Reconstruction -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section

/-- If disjoint non-touching connected species are assembled, the bitmap's
actual connected components are precisely those species. -/
theorem torusComponents_of_compatible_bitmaps (N : ℕ) [NeZero N]
    (F : Finset (Finset (TypedTorusCheck N))) (hC : pairAllowed (torusContourConflict N) F)
    (hConn : ∀ U ∈ F, torusConnectedSupport N U) :
    torusAllComponents N (torusTypedBitmap N (F.biUnion id)) = F := by
  classical
  let s := torusTypedBitmap N (F.biUnion id)
  have hActive : torusActiveSet N s = F.biUnion id := torusActiveSet_bitmap N _
  have hAct (U : Finset (TypedTorusCheck N)) (hU : U ∈ F) (a : TypedTorusCheck N)
    (ha : a ∈ U) : torusTypedBit N s a ≠ 0 :=
    by
    have hh : a ∈ torusActiveSet N s := hActive.symm ▸ mem_biUnion.mpr ⟨U, hU, ha⟩
    exact (mem_filter.mp hh).2
  have hEq (U : Finset (TypedTorusCheck N)) (hU : U ∈ F) (a : TypedTorusCheck N)
    (ha : a ∈ U) : torusSyndromeComponent N s a = U :=
    by
    ext b
    constructor
    · intro hb
      have hp := (mem_filter.mp hb).2
      induction hp with
      | refl => exact ha
      | @tail x y hpath he
        ih =>
        have hx := ih (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.1⟩, hpath⟩)
        have hY : y ∈ torusActiveSet N s := mem_filter.mpr ⟨mem_univ _, he.2.1⟩
        rw [hActive] at hY
        obtain ⟨V, hV, hy⟩ := mem_biUnion.mp hY
        by_cases hUV : U = V
        · rwa [hUV]
        · exact False.elim (hC U hU V hV hUV ⟨x, hx, y, hy, he.2.2⟩)
    · intro hb
      have hp := (hConn U hU).2 a ha b hb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hAct U hU b hb⟩, ?_⟩
      induction hp with
      | refl => exact .refl
      | @tail x y hpath he ih =>
        exact (ih he.1).tail ⟨hAct U hU x he.1, hAct U hU y he.2.1, he.2.2⟩
  change torusAllComponents N s = F
  ext U
  constructor
  · intro hU
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
    rw [hActive] at ha
    obtain ⟨V, hV, hav⟩ := mem_biUnion.mp ha
    rwa [hEq V hV a hav]
  · intro hU
    obtain ⟨a, ha⟩ := (hConn U hU).1
    exact mem_image.mpr ⟨a, hActive.symm ▸ mem_biUnion.mpr ⟨U, hU, ha⟩, hEq U hU a ha⟩

/-- The physical range restricted to syndromes with no wrapping-sized component. -/
abbrev TorusGoodSyndrome (N : ℕ) [NeZero N] (ell : ℕ) :=
  { s : ↥(LinearMap.range (torusSyndrome N)) // torusNoLarge N ell s.val }

/-- An admissible set of small contour species. -/
abbrev TorusSmallGas (N : ℕ) (ell : ℕ) :=
  { F : Finset (TorusSmallSpec N ell) //
    pairAllowed (fun a b : TorusSmallSpec N ell => torusContourConflict N a.val b.val) F }

theorem torusSmallGas_allowed_support (N : ℕ) (ell : ℕ) (F : TorusSmallGas N ell) :
    pairAllowed (torusContourConflict N) (F.val.image Subtype.val) := by
  classical
  intro A hA B hB hne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
  exact F.property a ha b hb (fun he => hne (congrArg Subtype.val he))

theorem torusSmallGas_components_eq (N : ℕ) [NeZero N] (ell : ℕ) (F : TorusSmallGas N ell) :
    torusAllComponents N (torusTypedBitmap N ((F.val.image Subtype.val).biUnion id)) =
      F.val.image Subtype.val :=
  by
  apply torusComponents_of_compatible_bitmaps N _ (torusSmallGas_allowed_support N ell F)
  intro U hU
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
  exact a.property.2.1

theorem torusSmallGas_union_realizable (N : ℕ) (ell : ℕ)
    (F : TorusSmallGas N ell) :
    torusTypedBitmap N ((F.val.image Subtype.val).biUnion id) ∈
      LinearMap.range (torusSyndrome N) :=
  by
  classical
  let V := F.val.image Subtype.val
  have hDisj : (V : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint :=
    by
    intro A hA B hB hAB
    exact
      torusContourConflict_disjoint N (torusSmallGas_allowed_support N ell F A hA B hB hAB)
  rw [← torusBitmap_sum_disjoint N V hDisj]
  apply Submodule.sum_mem
  intro U hU
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
  exact a.property.2.2

/-- Reconstruct the actual good syndrome directly, without assuming that all
arbitrary independent bits occur in the periodic Hamiltonian. -/
def torusSmallGasToGoodSyndrome (N : ℕ) [NeZero N] (ell : ℕ) (F : TorusSmallGas N ell) :
    TorusGoodSyndrome N ell :=
  ⟨⟨torusTypedBitmap N ((F.val.image Subtype.val).biUnion id),
      torusSmallGas_union_realizable N ell F⟩,
    by
    intro U hU
    rw [torusSmallGas_components_eq N ell F] at hU
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
    exact a.property.1⟩

end
end U1.Chi
