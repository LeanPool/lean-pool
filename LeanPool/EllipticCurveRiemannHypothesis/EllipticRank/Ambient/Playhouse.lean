/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Snapshot
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Performance
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Delivery
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Screen

/-! # Playhouses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq

/-- The scenery `p.toScenery` of the production `p`. -/
@[internal] def sceneOf (p : Hy Production) : Hy Scenery := ★(p.toScenery)

/-- A playhouse: a production `p` with stage limits, runnable views, bounds on width, pad, bits, `l`
and `L`, and a delivery `mill`. -/
structure Playhouse where
  /-- The underlying production of the playhouse, given as an element of `Hy Production`. -/
  p : Hy Production
  size : StageLimits (snapshot (sceneOf p))
  runs (v : View) : Runnable (frameOf p) v.level logHorizonCore
  width : ★(p.dial.width) ≤ StageSize.rolls
  pad : ★(p.pad) = EjN 14
  bits : ★(p.bits)+1 = Ejbits 30
  l : ★(p.dial.I.l) = EjN 15
  L : ★(p.dial.I.L) = Ej 16
  /-- The `FQ` delivery of the playhouse. -/
  mill : FQ.Delivery

namespace Playhouse
variable (z : Playhouse) (v : View)

/-- The soundstage `⟨snapshot (sceneOf z.p), z.size⟩` of the playhouse. -/
abbrev sound : Soundstage :=
  ⟨snapshot (sceneOf z.p), z.size⟩

/-- The raw data `z.sound.raw v` of the soundstage at the view `v`. -/
abbrev raw := z.sound.raw v
/-- The finish `z.sound.finish` of the soundstage of the playhouse. -/
abbrev finish := z.sound.finish

/-- The performance `⟨z.p, v.level, logHorizonCore, z.runs v⟩` of the playhouse at the view `v`. -/
abbrev showing : Performance :=
  ⟨z.p, v.level, logHorizonCore, z.runs v⟩

/-- The input of the showing of the playhouse at the view `v`. -/
abbrev input : FQ.Input := (z.showing v).input

/-- The zoom of the mid input to the high level, built from the level comparison and `g_large`. -/
abbrev zoom : FQ.Zoom (z.input .mid) :=
  ⟨View.high.level, by change View.mid.level ≤ _; trop, (z.input .high).g_large⟩

/-- The yield of the input at the view `v`, given by the mill. -/
abbrev fuel : FQ.Yield (z.input v) :=
  z.mill.gives _

/-- The chute from the mid fuel to the high fuel, given by `z.mill.chute`. -/
abbrev chute :
    FQ.Chute z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill :=
  z.mill.chute _

theorem bounds :
    (z.showing v).pad = EjN 14 ∧ (z.showing v).width ≤ StageSize.rolls :=
  ⟨z.pad,z.width⟩

instance airy : (z.showing v).Airy := by
  constructor
  obtain ⟨a,b⟩ := z.bounds v
  have c : 1 ≤ (z.showing v).width := by pstd; exact P.dial.width_ge
  rw [Performance.volume_eq, a]
  change v.level.Mod _
  trop [v.range]

theorem coin :
    (z.input v).l = Ej 15 ∧ (z.input v).L = Ej 16 := by
  rw [← EjN_cast 15, ← z.l, ← z.L]
  pstd; exact ⟨rfl,rfl⟩

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
