/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Shape
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Test

/-! # Stencils -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

namespace Fleet

open scoped Classical in
/-- The retained incidences at an output probe. -/
def kept (j : F.Entry) (s t : F.Slot) :=
  ∃ i, s = F.x j.1 i j.2.2 ∧ t = F.y j.1 j.2.1 i

end Fleet

open scoped Classical in
/-- Slot substitution and degeneration data. -/
structure Stencil (C : Frame S) (F : Fleet) (G : Type) where
  /-- slot window -/
  D : F.Slot → Set C.M
  /-- output window -/
  Z : F.Entry → Set C.M
  slot (s) : C.Window (D s)
  out (j) : C.Window (Z j)
  /-- The group tag assigned to each slot. -/
  tag : F.Slot → G
  /-- The relation on pairs of group tags attached to each output entry. -/
  edge : F.Entry → G → G → Prop
  /-- The real parameter `h` assigned to each chunk index. -/
  h : F.I → ℝ
  /-- The real parameter `R` assigned to each slot. -/
  R : F.Slot → ℝ
  /-- The real parameter `q` of the stencil. -/
  q : ℝ

open scoped Classical in
/-- The old symbol windows. -/
structure Desk (C : Frame S) (I G : Type) where
  /-- The old symbol window for each index, a window of the frame `C`. -/
  U : I → Set C.M
  win (i) : C.Window (U i)
  /-- The group tag assigned to each old symbol index. -/
  tag : I → G
  /-- uniform threshold for full readout (`cap` charges this per mass) -/
  d : ℝ

namespace Stencil
variable (J : Stencil C F G)

open scoped Classical in
/-- Term present in the slot-substituted readout. -/
def has (j : F.Entry) (s t : F.Slot) := J.edge j (J.tag s) (J.tag t)

open scoped Classical in
/-- Degeneration scores. -/
structure Scores where
  /-- The degeneration score of each slot as a real function on `C.M`. -/
  a : F.Slot → C.M → ℝ
  /-- The degeneration score of each output entry as a real function on `C.M`. -/
  b : F.Entry → C.M → ℝ
  cont_slot (s) : ContinuousOn (a s) (closure (J.D s))
  cont_out (j) : ContinuousOn (b j) (closure (J.Z j))
  agree : ∀ j s t, Fleet.kept j s t → ∀ p ∈ J.D s, ∀ r ∈ J.D t,
    a s p + a t r = b j (p+r)
  gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
    ∀ p ∈ J.D s, ∀ r ∈ J.D t, p+r ∈ J.Z j →
      b j (p+r) + 1 ≤ a s p + a t r

open scoped Classical in
/-- Adequate credit certificate. In particular, matrix-product terms
are present and land inside the output window, and scores pick them out. -/
structure Good : Prop where
  compact_slot (s) : IsCompact (closure (J.D s))
  compact_out (j) : IsCompact (closure (J.Z j))
  kept_has : ∀ j s t, Fleet.kept j s t → J.has j s t
  kept_sum : ∀ j s t, Fleet.kept j s t → J.D s + J.D t ⊆ J.Z j
  scores : Nonempty J.Scores
  high (j) : 0 < J.h j
  wet : F.Wet J.R J.q
  rate (s) : J.R s < C.mass (J.D s)

open scoped Classical in
/-- Compatibility with old-symbol data: coverage by the right windows,
and full threshold dominates output thresholds. -/
structure Fits (L : Desk C I G) : Prop where
  cover (s) : ∀ p ∈ closure (J.D s), ∃ i, J.tag s = L.tag i ∧ p ∈ L.U i
  low (j) : J.h j ≤ L.d
  pos : 0 < L.d

open scoped Classical in
/-- Credit claimed against quadratic readout by the `Bank` inequality. -/
def credit := F.payoff J.R J.q J.h

end Stencil

open scoped Classical in
/-- Charge full reads at unit rate per threshold per window mass. -/
def Desk.cap (L : Desk C I G) := ∑ i, L.d * C.mass (L.U i)

end OAI.NumberTheory.EllipticRank.Apex
