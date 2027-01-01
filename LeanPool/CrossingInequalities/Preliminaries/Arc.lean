/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib (The Formal Papers Authors, Apache-2.0).
PaperLib.Topology.Path.Arc
Revision a83cc06f548cf3e81555fba2de928e8d66fbe8e5
Selected lines 103–117, 157–179.
Imports and surrounding sections have been adapted for this package.

Reference from the original module

* Jacob Fox, Janos Pach, Andrew Suk, *Sunflowers in set systems of bounded dimension*,
  arXiv:2103.10497 (2021) (source licensed under CC BY 4.0).
-/
module

public import Mathlib.Topology.Subpath

import Mathlib.Tactic.Linarith
import TauCeti.Topology.Homotopy.Path

/-! # Subpaths and interiors of injective paths -/

public section

open Function Set
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- For an injective path `γ`, the affine subpath `γ.subpath s t` is injective if and only if
its parameter endpoints `s` and `t` are distinct. -/
theorem injective_subpath_iff {γ : Path x y} (hγ : Injective γ) (s t : I) :
    Injective (γ.subpath s t) ↔ s ≠ t := by
  rw [Path.coe_subpath, hγ.of_comp_iff]
  constructor
  · rintro h rfl
    exact zero_ne_one (h (by simp))
  · intro hne u v huv
    have hval : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) =
        (1 - (v : ℝ)) * (s : ℝ) + (v : ℝ) * (t : ℝ) := by
      simpa only [Icc.coe_convexComb, smul_eq_mul] using congrArg Subtype.val huv
    have hdiff : ((u : ℝ) - (v : ℝ)) * ((t : ℝ) - (s : ℝ)) = 0 := by linarith
    have hts : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h.symm)
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hts))

/-- Along an injective path `γ : Path x y`, a value `γ t` belongs to `{x, y}` if and only if
`t = 0` or `t = 1`. -/
theorem apply_mem_endpoints_iff {γ : Path x y} (hγ : Injective γ) (t : I) :
    γ t ∈ ({x, y} : Set X) ↔ t = 0 ∨ t = 1 := by
  have h0 : γ t = x ↔ t = 0 := (show γ t = x ↔ γ t = γ 0 by rw [γ.source]).trans hγ.eq_iff
  have h1 : γ t = y ↔ t = 1 := (show γ t = y ↔ γ t = γ 1 by rw [γ.target]).trans hγ.eq_iff
  rw [mem_insert_iff, mem_singleton_iff, h0, h1]

/-- Removing both endpoints from the range of an injective path leaves the image of `(0, 1)`. -/
theorem range_sdiff_endpoints_eq_image_Ioo {γ : Path x y} (hγ : Injective γ) :
    range γ \ {x, y} = γ '' Ioo (0 : I) 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, hnot⟩
    rw [apply_mem_endpoints_iff hγ, not_or] at hnot
    exact ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm hnot.1), lt_of_le_of_ne t.property.2 hnot.2⟩,
      rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_range_self t, ?_⟩
    rw [apply_mem_endpoints_iff hγ]
    rintro (rfl | rfl)
    · exact lt_irrefl (0 : I) ht.1
    · exact lt_irrefl (1 : I) ht.2

end Path

end
