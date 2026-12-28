/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FundamentalLocalizers.Components
public import LeanPool.FundamentalLocalizers.Duality

/-!
# Proper and smooth functors, and the `W`-equivalences over a base

Let `W` be a fundamental localizer, `S` a small category, and `f : X ⥤ Y` a functor over `S`, `Y`
being over `S` by `p : Y ⥤ S` and `X` by `f ⋙ p`. Besides `f ∈ W`, there are three notions of
`W`-equivalence over `S`:

* *fibrewise* (`IsFiberwiseEquivalence`): every `f_s : X_s ⥤ Y_s` on strict fibres is in `W`;
* *local over `S`* (`IsLocalEquivalence`): every `X/s ⥤ Y/s` is in `W`;
* *colocal over `S`* (`IsColocalEquivalence`): every `s\X ⥤ s\Y` is in `W`.

A local or colocal `W`-equivalence is in `W` (`IsLocalEquivalence.mem`, by the relative Theorem A,
and `IsColocalEquivalence.mem`, by its dual). A functor `p : X ⥤ S` is `W`-*proper*
(`IsProper`) when the categories under objects of the fibre inclusions `X_s ⥤ X/s` are
`W`-aspherical, and `W`-*smooth* (`IsSmooth`) when the categories over objects of
`X_s ⥤ s\X` are; these are Grothendieck's homotopically proper and smooth functors, with
contractible replaced by `W`-aspherical. Then:

* for `X` and `Y` proper over `S`, fibrewise and local `W`-equivalences coincide
  (`isFiberwiseEquivalence_iff_isLocalEquivalence_of_isProper`);
* for `X` and `Y` smooth over `S`, fibrewise and colocal `W`-equivalences coincide
  (`isFiberwiseEquivalence_iff_isColocalEquivalence_of_isSmooth`);
* for `X` and `Y` fibred over `S` (`IsSliceFibration`, `IsCosliceFibration`), the three notions
  coincide and imply `f ∈ W` (`isFiberwiseEquivalence_iff_of_fibration`).

**Direct images.** For `g : S ⥤ T`, the functor `g_! : Cat/S ⥤ Cat/T`, `(X, p) ↦ (X, p ⋙ g)`,
preserves local and colocal `W`-equivalences (`IsLocalEquivalence.comp`,
`IsColocalEquivalence.comp`): over `t : T`, the category `t\X` is fibred over `t\S`, with
categories under objects identified with the `s\X` (`StructuredArrow.preEquivalence`), and the
dual Theorem A over `t\S` concludes.

## References

* A. Grothendieck, *Les Dérivateurs*, chapter on localizers (1990–1991).
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005), § 3.2.
-/

@[expose] public section

namespace LeanPool.FundamentalLocalizers

open CategoryTheory LeanPool.HomotopyTheoryOfCategories

universe u

variable {W : MorphismProperty Cat.{u, u}} {X Y S : Type u} [SmallCategory X] [SmallCategory Y]
  [SmallCategory S]

/-- `p : X ⥤ S` is `W`-proper: for every `s`, the categories under objects of the fibre inclusion
`X_s ⥤ X/s` are `W`-aspherical. -/
def IsProper (W : MorphismProperty Cat.{u, u}) (p : X ⥤ S) : Prop :=
  ∀ (s : S) (z : CostructuredArrow p s), IsAspherical W (StructuredArrow z (fiberToOver p s))

/-- `p : X ⥤ S` is `W`-smooth: for every `s`, the categories over objects of the fibre inclusion
`X_s ⥤ s\X` are `W`-aspherical. -/
def IsSmooth (W : MorphismProperty Cat.{u, u}) (p : X ⥤ S) : Prop :=
  ∀ (s : S) (z : StructuredArrow s p), IsAspherical W (CostructuredArrow (fiberToUnder p s) z)

variable (W) (f : X ⥤ Y) (p : Y ⥤ S)

/-- `f` is a fibrewise `W`-equivalence over `S`: every `X_s ⥤ Y_s` is in `W`. -/
def IsFiberwiseEquivalence : Prop := ∀ s, W (fiberMap f p s).toCatHom

/-- `f` is a `W`-equivalence local over `S`: every `X/s ⥤ Y/s` is in `W`. -/
def IsLocalEquivalence : Prop := ∀ s, W (CostructuredArrow.pre f p s).toCatHom

/-- `f` is a `W`-equivalence colocal over `S`: every `s\X ⥤ s\Y` is in `W`. -/
def IsColocalEquivalence : Prop := ∀ s, W (StructuredArrow.pre s f p).toCatHom

variable {W f p} (hW : IsBasicLocalizer W)
include hW

/-- The fibre inclusions `X_s ⥤ X/s` of a `W`-proper functor are in `W`. -/
theorem IsProper.fiberToOver_mem {q : X ⥤ S} (h : IsProper W q) (s : S) :
    W (fiberToOver q s).toCatHom :=
  mem_of_isCoasphericalFunctor hW _ (h s)

/-- The fibre inclusions `X_s ⥤ s\X` of a `W`-smooth functor are in `W`. -/
theorem IsSmooth.fiberToUnder_mem {q : X ⥤ S} (h : IsSmooth W q) (s : S) :
    W (fiberToUnder q s).toCatHom :=
  mem_of_isAsphericalFunctor hW _ (h s)

/-- A `W`-equivalence local over `S` is in `W` (the relative Theorem A). -/
theorem IsLocalEquivalence.mem (h : IsLocalEquivalence W f p) : W f.toCatHom :=
  hW.of_slices f p h

/-- A `W`-equivalence colocal over `S` is in `W` (the dual relative Theorem A). -/
theorem IsColocalEquivalence.mem (h : IsColocalEquivalence W f p) : W f.toCatHom :=
  mem_of_structuredArrow hW f p h

/-- If the fibre inclusions `X_s ⥤ X/s`, `Y_s ⥤ Y/s` are in `W`, fibrewise and local
`W`-equivalences over `S` coincide. -/
theorem isFiberwiseEquivalence_iff_isLocalEquivalence
    (hX : ∀ s, W (fiberToOver (f ⋙ p) s).toCatHom) (hY : ∀ s, W (fiberToOver p s).toCatHom) :
    IsFiberwiseEquivalence W f p ↔ IsLocalEquivalence W f p :=
  forall_congr' fun s => fiberMap_mem_iff hW f p s (hX s) (hY s)

/-- If the fibre inclusions `X_s ⥤ s\X`, `Y_s ⥤ s\Y` are in `W`, fibrewise and colocal
`W`-equivalences over `S` coincide. -/
theorem isFiberwiseEquivalence_iff_isColocalEquivalence
    (hX : ∀ s, W (fiberToUnder (f ⋙ p) s).toCatHom) (hY : ∀ s, W (fiberToUnder p s).toCatHom) :
    IsFiberwiseEquivalence W f p ↔ IsColocalEquivalence W f p :=
  forall_congr' fun s => mem_iff_of_comm_sq hW _ _ _ _ rfl (hX s) (hY s)

/-- For `X` and `Y` `W`-proper over `S`, fibrewise and local `W`-equivalences coincide. -/
theorem isFiberwiseEquivalence_iff_isLocalEquivalence_of_isProper (hX : IsProper W (f ⋙ p))
    (hY : IsProper W p) : IsFiberwiseEquivalence W f p ↔ IsLocalEquivalence W f p :=
  isFiberwiseEquivalence_iff_isLocalEquivalence hW (hX.fiberToOver_mem hW) (hY.fiberToOver_mem hW)

/-- For `X` and `Y` `W`-smooth over `S`, fibrewise and colocal `W`-equivalences coincide. -/
theorem isFiberwiseEquivalence_iff_isColocalEquivalence_of_isSmooth (hX : IsSmooth W (f ⋙ p))
    (hY : IsSmooth W p) : IsFiberwiseEquivalence W f p ↔ IsColocalEquivalence W f p :=
  isFiberwiseEquivalence_iff_isColocalEquivalence hW (hX.fiberToUnder_mem hW)
    (hY.fiberToUnder_mem hW)

/-- For `X` and `Y` fibred over `S` (tested on the categories over and under objects), the
fibrewise, local and colocal `W`-equivalences over `S` coincide, and they are in `W`. -/
theorem isFiberwiseEquivalence_iff_of_fibration (hX : IsSliceFibration W (f ⋙ p))
    (hX' : IsCosliceFibration W (f ⋙ p)) (hY : IsSliceFibration W p)
    (hY' : IsCosliceFibration W p) :
    (IsFiberwiseEquivalence W f p ↔ IsLocalEquivalence W f p) ∧
      (IsFiberwiseEquivalence W f p ↔ IsColocalEquivalence W f p) ∧
      (IsFiberwiseEquivalence W f p → W f.toCatHom) := by
  have h1 := isFiberwiseEquivalence_iff_isLocalEquivalence hW hX.fiberToOver_mem
    hY.fiberToOver_mem
  exact ⟨h1, isFiberwiseEquivalence_iff_isColocalEquivalence hW hX'.fiberToUnder_mem
    hY'.fiberToUnder_mem, fun h => (h1.1 h).mem hW⟩

/-! ### Direct images -/

variable {T : Type u} [SmallCategory T] (g : S ⥤ T)

/-- The direct image `g_!` preserves colocal `W`-equivalences: a `W`-equivalence colocal over `S`
is colocal over `T`. -/
theorem IsColocalEquivalence.comp (h : IsColocalEquivalence W f p) :
    IsColocalEquivalence W f (p ⋙ g) := fun t => by
  refine mem_of_structuredArrow hW (StructuredArrow.pre t f (p ⋙ g)) (StructuredArrow.pre t p g)
    fun z => ?_
  have hi : W (StructuredArrow.preEquivalenceInverse (f ⋙ p) z).toCatHom :=
    functor_mem_of_adjunction hW (StructuredArrow.preEquivalence (f ⋙ p) z).symm.toAdjunction
  have hj : W (StructuredArrow.preEquivalenceInverse p z).toCatHom :=
    functor_mem_of_adjunction hW (StructuredArrow.preEquivalence p z).symm.toAdjunction
  exact (mem_iff_of_comm_sq hW (StructuredArrow.pre z.right f p)
    (StructuredArrow.preEquivalenceInverse (f ⋙ p) z)
    (StructuredArrow.preEquivalenceInverse p z) _ rfl hi hj).1 (h z.right)

/-- The direct image `g_!` preserves local `W`-equivalences: a `W`-equivalence local over `S` is
local over `T`. -/
theorem IsLocalEquivalence.comp (h : IsLocalEquivalence W f p) :
    IsLocalEquivalence W f (p ⋙ g) := fun t => by
  refine hW.of_slices (CostructuredArrow.pre f (p ⋙ g) t) (CostructuredArrow.pre p g t)
    fun z => ?_
  have hi : W (CostructuredArrow.preEquivalence.inverse (f ⋙ p) z).toCatHom :=
    functor_mem_of_adjunction hW (CostructuredArrow.preEquivalence (f ⋙ p) z).symm.toAdjunction
  have hj : W (CostructuredArrow.preEquivalence.inverse p z).toCatHom :=
    functor_mem_of_adjunction hW (CostructuredArrow.preEquivalence p z).symm.toAdjunction
  exact (mem_iff_of_comm_sq hW (CostructuredArrow.pre f p z.left)
    (CostructuredArrow.preEquivalence.inverse (f ⋙ p) z)
    (CostructuredArrow.preEquivalence.inverse p z) _ rfl hi hj).1 (h z.left)

end LeanPool.FundamentalLocalizers
