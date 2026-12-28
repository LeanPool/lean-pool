/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PlaneRestC

/-!
# Textbook facts on plane topology and coverings, derived from a short list

The following hypotheses of the project, all labelled ACCEPTED at their definitions, are proved
here exactly as stated from `CoverFacts.PlaneUnif`, `Ident.RiemannMapping`,
`CoverFacts.Caratheodory`,
`Annul.Schoenflies` and `RootMap.Flower` (all ACCEPTED).

| fact | theorem | from |
|---|---|---|
| `Pseudo.DiskChart` | `diskChart` (A) | `RiemannMapping` |
| `Pseudo.CollapseFact` | `collapseFact` (B) | `RiemannMapping`, `Caratheodory` |
| `OuterB.JordanRiemann` | `jordanRiemann` (A) | `RiemannMapping`, `Caratheodory`, `Schoenflies` |
| `ArmLoop.JordanIndex` | `jordanIndex` (A) | `RiemannMapping`, `Caratheodory`, `Schoenflies` |
| `Prim.JordanFact` | `jordanFact` (A) | `Schoenflies` |
| `Prim.ArcFact` | `arcFact` (E) | nothing |
| `Moving.Uniformization` | `movingUniformization` (C) | `PlaneUnif` |
| `Cusp.Uniformization`, field `chart` | `cuspChart` (C) | `PlaneUnif` |
| `FinOrb.CuspUniformization` | `cuspUniformization` (C) | `PlaneUnif` |
| `AMap.ParabolicFact` | `parabolicFact` (D) | `Flower` |
| `SatRoot.LeauFatou` | `RootMap.Flower.leauFatou` (in `MLC/RootMap.lean`) | `Flower` |

The field `area` of `Cusp.Uniformization` (Gauss-Bonnet) is not proved; it is the hypothesis of
`cuspUnif`.
-/

public section

open Set MeasureTheory
open scoped Real

namespace MLC.PlaneRest

/--
`Cusp.Uniformization` from `PlaneUnif` and its field `area`. `hA`: ACCEPTED (Gauss-Bonnet: `ℂ \ E`
has hyperbolic area `2π(#E - 1)`).
-/
theorem cuspUnif (hU : CoverFacts.PlaneUnif)
    (hA :
      ∀ E : Finset ℂ,
        (E : Set ℂ).Nontrivial →
          ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Cusp.lam (E : Set ℂ)ᶜ z ^ 2) =
            ENNReal.ofReal (2 * π * (E.card - 1))) :
    Cusp.Uniformization :=
  ⟨cuspChart hU, hA⟩

end MLC.PlaneRest
