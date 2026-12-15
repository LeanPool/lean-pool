/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Matrix.CornerMorita
public import LeanPool.Dart.Proofs.Matrix.Morita
public import LeanPool.Dart.Proofs.Products.PiInjective
public import Mathlib.Tactic.Positivity.Finset

/-! # Metaproperties of `P80` (self-injective)

DART records `MP1` (Morita invariance), `MP2` (matrix rings), `MP5` (finite products, via the
generic `MP5_of_MP6` bridge), `MP6` (**arbitrary** products, proved directly,
`DartLean/Slop/Products/PiInjective.lean`), and `MP8` (full-idempotent corner).  All five are now
    proved;
`MP2` and `MP8` both come from `DartLean/Slop/Matrix/CornerMorita.lean`, and `MP1` is then the
    generic
`MP1_of_MP2_and_MP8` bridge.

* `MP6_P80` is `DartLean.injective_pi`: unlike Noetherian/Artinian-ness, self-injectivity of a
  product does *not* need finiteness of the index — the coordinatewise Baer's-criterion extension
  in `PiInjective.lean` works for an arbitrary index type. `MP5_P80` then comes for free via the
  generic `MP5_of_MP6` bridge.
* `MP8_P80` is now proved, via `DartLean/Slop/Matrix/CornerMorita.lean`: for a **full**
    idempotent `e`
  the functor `M ↦ e • M` really is an equivalence `ModuleCat R ≌ ModuleCat eRe`
  (`Corner.equivalence`), so it preserves injective objects
  (`Functor.preservesInjectiveObjects_of_isEquivalence`); `R ∙ e` is a summand of the injective
  module `_R R`, and `Corner.spanIdealEquiv` identifies `e • (R ∙ e)` with `_eRe eRe`.
-/

@[expose] public section

namespace DartLean



/-- **Matrix rings.**  `Corner.injective_matrix` (`DartLean/Slop/Matrix/CornerMorita.lean`): `E₀₀`
    is a
full idempotent of `Mₙ(R)` whose corner is `R`, so the corner equivalence run backwards makes the
column module `Mₙ(R)·E₀₀` injective, and `Mₙ(R) ≅ (Mₙ(R)·E₀₀)ⁿ`. -/
@[dart_metaproperty]
theorem MP2_P80 : MP2 P80 := by
  dsimp [MP2, P80, RingProperty.left]
  intro R _ n hn hR
  exact Corner.injective_matrix hn hR

/-- **Arbitrary products.** `injective_pi`, `DartLean/Slop/Products/PiInjective.lean` —
    self-injectivity of
a product does not need finiteness of the index. -/
@[dart_metaproperty]
theorem MP6_P80 : MP6 P80 := by
  dsimp [MP6, P80, RingProperty.left]
  intro ι _ R _ hR
  exact injective_pi R hR

/-- **Finite products.** A free specialization of `MP6_P80` via the generic `MP5_of_MP6`
bridge. -/
@[dart_metaproperty]
theorem MP5_P80 : MP5 P80 := MP5_of_MP6 MP6_P80

/-- **The full-idempotent corner.**  `Corner.injective_corner`
(`DartLean/Slop/Matrix/CornerMorita.lean`): for a full idempotent `e` the functor `M ↦ e • M` is an
equivalence `ModuleCat R ≌ ModuleCat eRe` (`Corner.equivalence`), equivalences preserve injective
objects, and `Corner.spanIdealEquiv` identifies `e • (R ∙ e)` with the regular `eRe`-module.  Lam,
*Lectures on Modules and Rings*, GTM 189, (18.24)/(18.33). -/
@[dart_metaproperty]
theorem MP8_P80 : MP8 P80 := by
  dsimp [MP8, P80, RingProperty.left]
  intro R _ e idem hfull hR
  exact Corner.injective_corner idem hfull hR

/-- **Morita invariance.**  Now a formal consequence of `MP2_P80` and `MP8_P80` via the
generic bridge `MP1_of_MP2_and_MP8` (`DartLean/Slop/Matrix/Morita.lean`), whose input — every
    ring
Morita equivalent to `R` is a full idempotent corner of some `Mₙ(R)` — is
`Morita.exists_fullIdempotent_corner_equiv`. -/
@[dart_metaproperty]
theorem MP1_P80 : MP1 P80 := MP1_of_MP2_and_MP8 MP2_P80 MP8_P80

end DartLean
