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

For a site `(C, J)` admitting sheafification of `Type w`-valued presheaves, `Sheaf J (Type w)`
is a regular category in the sense of Mathlib's `CategoryTheory.Regular`. It has finite limits,
coequalizers of kernel pairs, and regular epimorphisms stable under base change. The value
universe `w` is independent of the object and morphism universes of the site.

Mathlib shows that every epimorphism of `Sheaf J (Type w)` is regular
(`IsRegularEpiCategory (Sheaf J (Type w))`, in `Mathlib.CategoryTheory.Sites.RegularEpi`), and
Tau Ceti shows that its epimorphisms are stable under base change
(`CategoryTheory.Sheaf.isStableUnderBaseChange_epimorphisms_types`, through local surjectivity).
So the regular epimorphisms are the epimorphisms (`regularEpi_sheaf_eq_epimorphisms`), and
their stability under base change is that of the epimorphisms.

## Main results

* `LeanPool.ToposTheoreticBridges.regular_sheaf` gives a `Regular` instance for
  `Sheaf J (Type w)`.

Mathlib's `CategoryTheory.Regular.exists_inf_pullback_eq_exists_inf` now applies directly to
subobjects of sheaves. The existential image along `f` of `A' ⊓ f⁻¹ B'` is the meet of the
existential image of `A'` with `B'`. The regular-category API also provides strong epi-mono
factorisations (`CategoryTheory.Regular.hasStrongEpiMonoFactorisations`) and preregularity.

## References

* P. T. Johnstone, *Sketches of an Elephant*, A1.3 (regular categories).
-/

@[expose] public section

universe v u w

open CategoryTheory

namespace LeanPool.ToposTheoreticBridges

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J (Type w)]

/-- In the category of sheaves of sets, the regular epimorphisms are exactly the epimorphisms. -/
theorem regularEpi_sheaf_eq_epimorphisms :
    MorphismProperty.regularEpi (Sheaf J (Type w)) = MorphismProperty.epimorphisms _ := by
  ext X Y f
  rw [MorphismProperty.regularEpi_iff, MorphismProperty.epimorphisms.iff]
  exact ⟨fun h => RegularEpi.epi f h.regularEpi.some,
    fun _ => IsRegularEpiCategory.regularEpiOfEpi f⟩

/-- Sheaves of sets form a regular category when sheafification exists. They have finite limits
and coequalizers of kernel pairs. Their epimorphisms are regular and stable under base change. -/
instance regular_sheaf : Regular (Sheaf J (Type w)) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := by
    rw [regularEpi_sheaf_eq_epimorphisms J]
    infer_instance

end LeanPool.ToposTheoreticBridges
