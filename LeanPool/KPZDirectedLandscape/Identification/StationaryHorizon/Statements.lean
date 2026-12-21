/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.DZLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

/-! # Packet PK9 statements for the Dauvergne–Zhang consumer

Exact statements of memo nodes SH6(a) (U6-marg), SH6(b) (U6-pair) and SH15 (U6, the invariance
clause of Dauvergne–Zhang arXiv:2412.13032v3, Theorem 2.9), for DZ's tuple `dzHorizon` of (16)
under `dzInputLaw a` (independent Brownian motions, diffusion coefficient `2`, slopes `a`).

SH6(a) and SH6(b) are proved here. SH15 is stated only (phase b of the packet).

The metric composition of a path with a landscape slab is DZ (9):
`(f ◇ L_{s,t})(y) = sup_x f(x) + L(x, s; y, t)`, where `L(x, s; y, t) = g ![x, y, s, t]` for a
DOV landscape `g`, i.e. `continuumLandscapeSlab s t _ g (x, y)`. -/

public section

open MeasureTheory

namespace KPZIdentification.StationaryHorizon

open KPZDirectedLandscape.Brownian (brownianLaw)
open PathLaws.DL.Draft (DirectedLandscapeDomain IsDirectedLandscapeLaw)

/-- DZ (9) for a path and a two-parameter field: `(f ◇ S)(y) = sup_x (f x + S (x, y))`. -/
@[expose] noncomputable def supConv (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) : ℝ :=
  sSup (Set.range fun x => f x + S (x, y))

/-- The recentered composition `y ↦ (f ◇ S)(y) - (f ◇ S)(0)` as a continuous path (junk value
`0` if it is not continuous). -/
@[expose] noncomputable def supConvCentered (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  open Classical in
  if h : Continuous (fun y => supConv f S y - supConv f S 0) then ⟨_, h⟩ else 0

/-- **Node SH6(a)** (U6-marg): each `R_i` is a Brownian motion with diffusion coefficient `2` and
slope `a_i`. -/
def DZMarginalStatement : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ i : Fin k,
    (dzInputLaw a).map (fun B => dzHorizon B i) = (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))

/-- **Node SH6(b)** (U6-pair): every strictly increasing subtuple of `R` has the law of DZ's
tuple with the corresponding slopes; for `m = 2` this is the pair projection. -/
def DZProjectionStatement : Prop :=
  ∀ (k m : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ φ : Fin m → Fin k, StrictMono φ →
    (dzInputLaw a).map (fun B j => dzHorizon B (φ j)) = (dzInputLaw (a ∘ φ)).map dzHorizon

/-- **Node SH15** (U6; DZ Theorem 2.9, invariance clause): if `R` is independent of the directed
landscape `L`, then for `s < t`, `(R_i ◇ L_{s,t} - (R_i ◇ L_{s,t})(0))_i` has the law of `R`. -/
def DZStationarityStatement : Prop :=
  ∀ (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)), IsDirectedLandscapeLaw P →
    ∀ (k : ℕ) (a : Fin k → ℝ), StrictMono a → ∀ (s t : ℝ) (hst : s < t),
      ((dzInputLaw a).prod (P : Measure C(DirectedLandscapeDomain, ℝ))).map
          (fun q i => supConvCentered (dzHorizon q.1 i)
            (PathLaws.DL.continuumLandscapeSlab s t hst q.2)) =
        (dzInputLaw a).map dzHorizon

theorem dzMarginalStatement_holds : DZMarginalStatement :=
  fun _ a ha i => dzHorizon_marginal a ha i

theorem dzProjectionStatement_holds : DZProjectionStatement :=
  fun _ _ a ha φ hφ => dzHorizon_projection a ha φ hφ

end KPZIdentification.StationaryHorizon
