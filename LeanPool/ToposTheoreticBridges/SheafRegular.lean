/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Sheaf topoi are regular categories

For a small site `(C, J)`, the topos `Sheaf J (Type u)` is a regular category in the sense of
Mathlib's `CategoryTheory.Regular`: it has finite limits, coequalizers of kernel pairs, and
regular epimorphisms stable under base change.

Mathlib shows that every epimorphism of `Sheaf J (Type u)` is regular
(`IsRegularEpiCategory (Sheaf J (Type u))`, in `Mathlib.CategoryTheory.Sites.RegularEpi`), and
Tau Ceti shows that its epimorphisms are stable under base change
(`CategoryTheory.Sheaf.isStableUnderBaseChange_epimorphisms_types`, through local surjectivity).
So the regular epimorphisms are the epimorphisms (`regularEpi_sheaf_eq_epimorphisms`), and
their stability under base change is that of the epimorphisms.

## Main results

* `LeanPool.ToposTheoreticBridges.regular_sheaf`: `Sheaf J (Type u)` is a regular category;
* `LeanPool.ToposTheoreticBridges.exists_inf_pullback_eq_exists_inf_sheaf`: Frobenius
  reciprocity in `Sheaf J (Type u)`, the existential image along `f` of `A' ⊓ f⁻¹ B'` being
  the meet of the existential image of `A'` with `B'`.

Through Mathlib's API for regular categories, `Sheaf J (Type u)` then also has strong epi-mono
factorisations (`CategoryTheory.Regular.hasStrongEpiMonoFactorisations`) and is preregular.

## References

* P. T. Johnstone, *Sketches of an Elephant*, A1.3 (regular categories).
-/

@[expose] public section

universe u

open CategoryTheory

namespace LeanPool.ToposTheoreticBridges

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- In the topos of sheaves of sets on a small site, the regular epimorphisms are exactly the
epimorphisms. -/
theorem regularEpi_sheaf_eq_epimorphisms :
    MorphismProperty.regularEpi (Sheaf J (Type u)) = MorphismProperty.epimorphisms _ := by
  ext X Y f
  rw [MorphismProperty.regularEpi_iff, MorphismProperty.epimorphisms.iff]
  exact ⟨fun h => RegularEpi.epi f h.regularEpi.some,
    fun _ => IsRegularEpiCategory.regularEpiOfEpi f⟩

/-- The topos of sheaves of sets on a small site is a regular category: it has finite limits
and coequalizers of kernel pairs, and its regular epimorphisms, which are its epimorphisms,
are stable under base change. -/
instance regular_sheaf : Regular (Sheaf J (Type u)) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := by
    rw [regularEpi_sheaf_eq_epimorphisms J]
    infer_instance

/-- Frobenius reciprocity in the topos of sheaves of sets on a small site: for `f : A ⟶ B`
and subobjects `A'` of `A` and `B'` of `B`, the image along `f` of `A' ⊓ f⁻¹ B'` is the meet
of the image of `A'` with `B'`. -/
theorem exists_inf_pullback_eq_exists_inf_sheaf {A B : Sheaf J (Type u)} (f : A ⟶ B)
    (A' : Subobject A) (B' : Subobject B) :
    (Subobject.«exists» f).obj (A' ⊓ (Subobject.pullback f).obj B') =
      (Subobject.«exists» f).obj A' ⊓ B' :=
  Regular.exists_inf_pullback_eq_exists_inf f A' B'

end LeanPool.ToposTheoreticBridges
