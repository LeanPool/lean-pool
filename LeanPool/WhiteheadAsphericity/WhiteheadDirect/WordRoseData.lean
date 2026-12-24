/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RoseCW

/-!
# A marked rose with prescribed intervals on every attaching loop
-/

@[expose] public section

open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

/-- Interpret an oriented generator as the generator or its inverse in the free group. -/
def Plan.letter {L : Type} (a : L × Bool) : FreeGroup L :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

/-- A CW rose with one characteristic disk for each prescribed cyclic word. -/
structure WordRose (J L : Type) (w : J → List (L × Bool)) where
  /-- The finite CW stage of the presented rose. -/
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  /-- The disk attachment presenting the stage over the lower bouquet. -/
  disks : Attachment stage.carrier J 2
  /-- The common base point of the bouquet. -/
  pt : disks.lower
  /-- The bouquet of generator loops. -/
  b : Rose.Bouquet L pt
  /-- The attaching loop that reads each prescribed word. -/
  loop : J → Path pt pt
  bottom : ∀ j s, disks.chart j (Rose.square s 0) = (loop j s).val
  sides : ∀ j s r, s = 0 ∨ s = 1 ∨ r = 1 → disks.chart j (Rose.square s r) = pt.val
  interval : ∀ j a u v, w j = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    loop j s = b.edge a.1 (if a.2 then t else unitInterval.symm t)

end WhiteheadDirect
