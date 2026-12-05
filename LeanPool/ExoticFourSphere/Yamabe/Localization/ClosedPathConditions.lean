/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.FamilyDef
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.ChernWeil
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.IsolatedSolutions
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuarticBoundsDef

/-!
Interfaces for *closed* equation paths.

* `PathConditions` is an equation homotopy endowed with a guard specifying an
  island in the parameterized moduli space, for each combined structure
  of target charge. At the *end*, guard is automatic on solutions; in the
  interior we don't claim compactness of unguarded solutions.
* `EndpointConditions` is a predicate on an equation, asserting that for each combined
  structure of target charge the full unrestricted moduli space is an
  island, and that there are no solutions in lower charges on the grid.
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Localization.Closed

open Manifolds Monopole Clutching Fredholm Set
open scoped Yamabe.NormedInstances

venue X (Rn 4)

/-- A guard-protected path ending at the surgery equation `q`. -/
structure PathConditions (o : Orientation X) (P : Bundle X SO4) (q : Equation X) where
  /-- Path of `PathConditions`, of type `ℝ → Equation X`. -/
  path : ℝ → Equation X
  /-- Guard of `PathConditions`, of type `ℝ → Bundle X SpinGaugeGroup → Configuration X → Prop`. -/
  guard : ℝ → Bundle X SpinGaugeGroup → Configuration X → Prop
  smooth : Equation.RegularFamily P path
  positive : ∀ t, (path t).solderForm.orient = o
  surgery : path 1 = q
  release (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P →
    charge o B.adjointGaugeBundle = target →
    ∀ z, B.SmoothConfig ⊤ z → q.operator B z = 0 → guard 1 B z
  guard_iso (t : ℝ) (B C : Bundle X SpinGaugeGroup) :
    B.Regular ⊤ → B.rotationBundle = P → C.Regular ⊤ → C.rotationBundle = P →
    ∀ g, B.Gauge C ⊤ g →
      ∀ z, B.SmoothConfig ⊤ z → guard t B z → guard t C (B.act C g z)
  isolatedLocusOn (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P →
    charge o B.adjointGaugeBundle = target →
    IsolatedFamily path univ B univ (fun t ↦ guard t B)
  isolatedLocus (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P →
    charge o B.adjointGaugeBundle = target →
    IsolatedLocus q B univ (fun _ ↦ True)

/-- Predicate required of a terminal equation before computing degree. -/
structure EndpointConditions (o : Orientation X) (P : Bundle X SO4) (q : Equation X) : Prop where
  isolatedLocus (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P →
    charge o B.adjointGaugeBundle = target →
    IsolatedLocus q B univ (fun _ ↦ True)
  lower (B : Bundle X SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = P →
    chargeLattice (charge o B.adjointGaugeBundle) → charge o B.adjointGaugeBundle < target →
      ∀ z, B.SmoothConfig ⊤ z → q.operator B z ≠ 0
  coercive : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x

end Yamabe.Localization.Closed

end

end ExoticFourSphere
