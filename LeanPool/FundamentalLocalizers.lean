/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.FundamentalLocalizers.Basic
public import LeanPool.FundamentalLocalizers.Duality
public import LeanPool.FundamentalLocalizers.Components
public import LeanPool.FundamentalLocalizers.OverBase
public import LeanPool.FundamentalLocalizers.LocalizedEquivalence
public import LeanPool.FundamentalLocalizers.Adjunction
public import LeanPool.FundamentalLocalizers.FibrantReplacement

/-!
# Fundamental localizers, duality, and W-equivalences over a base

Source: url:https://www.numdam.org/item/AST_2005__301__R1_0/
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.FundamentalLocalizers.mem_iff_op`,
  `LeanPool.FundamentalLocalizers.mem_of_isCoasphericalFunctor`,
  `LeanPool.FundamentalLocalizers.isAspherical_op_iff`,
  `LeanPool.FundamentalLocalizers.mem_of_bijective_of_components`,
  `LeanPool.FundamentalLocalizers.isTotallyAspherical_W₀_iff`,
  `LeanPool.FundamentalLocalizers.not_isTotallyAspherical_Winfty_singleObj`,
  `LeanPool.FundamentalLocalizers.isFiberwiseEquivalence_iff_isLocalEquivalence_of_isProper`,
  `LeanPool.FundamentalLocalizers.isFiberwiseEquivalence_iff_isColocalEquivalence_of_isSmooth`,
  `LeanPool.FundamentalLocalizers.IsLocalEquivalence.comp`,
  `LeanPool.FundamentalLocalizers.IsColocalEquivalence.comp`,
  `LeanPool.FundamentalLocalizers.emballage`,
  `LeanPool.FundamentalLocalizers.fibrantObjects_localization_equivalence`,
  `LeanPool.FundamentalLocalizers.BaseChangeCube.mem`
Tags: fundamental-localizers, homotopy-theory-of-categories, quillen-theorem-a, localization
MSC: 55U35, 18N40, 18E35
-/

/-!
## Overview

A *fundamental localizer* (Grothendieck's *localisateur fondamental*, also called a *basic
localizer*) is a class `W` of functors between small
categories which is weakly saturated, contains `A ⥤ e` whenever `A` has a terminal object, and
satisfies the relative form of Quillen's Theorem A. The axioms, `W₀`, `W₋₁`, the minimal
fundamental localizer `W∞`, Theorem A and the membership of functors with an adjoint are those of
the project `LeanPool.HomotopyTheoryOfCategories`, on which this project builds.

* `LeanPool.FundamentalLocalizers.Basic`: the axioms on composites of functors, Grothendieck's
  variant of the axioms, `W₀`-asphericity as connectedness, and total asphericity: for `W₀` it is
  the connectedness of products of representables, while `B(ℤ/2)` is totally `W₋₁`-aspherical but
  not totally `W∞`-aspherical;
* `LeanPool.FundamentalLocalizers.Duality`: contractible categories, the twisted arrow category,
  `F ∈ W ↔ Fᵒᵖ ∈ W`, the dual Theorem A, and `A` aspherical iff `Aᵒᵖ` is;
* `LeanPool.FundamentalLocalizers.Components`: functors bijective on components and in `W` on
  each component, the mapping path category `Comma f (𝟭 X)`, strict fibres, and fibrations
  tested on the categories over objects;
* `LeanPool.FundamentalLocalizers.OverBase`: proper and smooth functors, fibrewise, local and
  colocal `W`-equivalences over a base, their comparison, and the direct image along a functor
  of bases;
* `LeanPool.FundamentalLocalizers.LocalizedEquivalence`: equivalences of localized categories
  induced by functors linked to the identities, and the « emballage » theorem;
* `LeanPool.FundamentalLocalizers.Adjunction`: the adjunction `ρ ⊣ Cbar` between two localizations
  of a category, induced by a functor of path categories, with `Cbar` fully faithful;
* `LeanPool.FundamentalLocalizers.FibrantReplacement`: lifts against fibrant objects, the
  equivalence between the localization of the fibrant objects and that of the whole category,
  and the stability of weak equivalences between fibrations under base change.

Cisinski's theorem that `W∞` is the class of weak homotopy equivalences, and Grothendieck's
derivators, are not formalised here.

The Lean proofs were first written in the GrothendieckArchivesProofs project and are restated
here under standard names.

References: A. Grothendieck, *Pursuing Stacks* (1983), arXiv:2111.01000; A. Grothendieck,
*Les Dérivateurs* (1990–1991), edited by M. Künzer, J. Malgoire and G. Maltsiniotis;
G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005);
D.-C. Cisinski, *Les préfaisceaux comme modèles des types d'homotopie*, Astérisque 308 (2006).
-/
