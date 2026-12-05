/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.Marker
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Deck.CoverData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Labels
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.ChernWeil
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.IsolatedSolutions
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Linearization
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.InfinitesimalAction
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold

/-!
# Marking: Neighborhood Seed
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances

open Yamabe.Clutching Yamabe.Fredholm Yamabe.TorusCap.Chambers

venues X E

/-- Canonical solution, unique and formally regular, with the old active marking;
deck transformation which will produce the factor of two. -/
structure ReferenceData (o : Orientation X) (P : Bundle X SO4)
    (j : DiskBundle → X) (r : DiskBundle → SO4)
    (q : Equation X)
    (W : Bundle X SpinGaugeGroup → Configuration X → Prop)
    (B : Bundle X SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup) (z : Configuration X) (h : X
      → SpinGaugeGroup) : Prop where
  good : B.Regular ⊤
  rot : B.rotationBundle = P
  charge : charge o B.adjointGaugeBundle = target
  isMark : IsMark j r B v
  sol : SolutionSet q B z
  marked : marked .old active₂ j B v (W B) z
  regular : ∀ dz : Configuration X, B.configDifferences.SmoothSection ⊤ dz →
    q.linearization B z dz = 0 →
    ∃ ξ, B.gaugeAlgebraBundle.SmoothSection ⊤ ξ ∧ B.actionDerivative ξ z = dz
  gauge : B.Gauge B ⊤ h
  deck : Deck.Witness P B h
  wind : Label.windingPair (capGauge j v v h) = (Label.centralInvolution, 1)
  unique : ∀ B' : Bundle X SpinGaugeGroup, B'.Regular ⊤ → B'.rotationBundle = P →
    Clutching.charge o B'.adjointGaugeBundle = target →
    ∀ z', SolutionSet q B' z' → W B' z' →
      ∃ g, B.Gauge B' ⊤ g ∧ B.act B' g z = z'

/-- Starting condition for the old-slope path. -/
def OpeningSeed (o : Orientation X) (P : Bundle X SO4)
    (j : DiskBundle → X) (r : DiskBundle → SO4)
    (q : Equation X)
    (W : Bundle X SpinGaugeGroup → Configuration X → Prop) : Prop :=
  ∃ B v z h, ReferenceData o P j r q W B v z h

end Yamabe.TorusCap.Marking

end

end

end ExoticFourSphere
