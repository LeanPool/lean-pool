/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Pilot

/-! # The engine, motor, paper and grid of the kit -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

/-- The cable wire on `z.w` with the data of the tape cable. -/
abbrev tinwire : a.b.W := { tin a.reel with w := z.w }
/-- The product of the thin wire with itself. -/
abbrev pairwire : a.b.W := Knobs.prod a.tinwire a.tinwire

theorem takes {f : z.sigX.Arr z.w z.w}
    (n : a.top.image f ≤ a.top) (d : z.den.image f ≤ z.den) :
    Takes a.tinwire a.tinwire f := by
  intro U k
  have e : edge a.tinwire U = U := tin_edge _
  rw [e]
  rcases k with rfl|rfl
  · exact Zone.image_le_iff.mp n
  · exact Zone.image_le_iff.mp d

/-- The motor on the dropped parameters with the booth's signature, gauge and track arrows lifted
from `z`. -/
abbrev engine : Motor r.drop where
  sigX := a.b.reel.sig
  Q := a.b.gauge
  w := a.tinwire
  track A := clasp _ _ (z.track A) (a.takes (a.bounded.top_track A) (a.bounded.den_track A))
  legal_track := by legal
  track_one := byUp z.track_one
  track_mul h k := byUp (z.track_mul h k)
  track_add h k := byUp (z.track_add h k)
  unit := 1

/-- The chassis formed from the dropped parameters and the engine. -/
abbrev chassis : Chassis := ⟨_,a.engine⟩

/-- The grid motor on the chassis, with struts lifted from the grid action. -/
abbrev motor : GridMotor a.chassis where
  strut M := clasp _ _ (a.grid.strut M)
    (a.takes (a.bounded.top_strut M) (a.grid.den_img M))
  legal_strut := by legal
  strut_one := byUp a.grid.strut_one
  strut_add M N := byUp (a.grid.strut_add M N)
  strut_mul M N := byUp (a.grid.strut_mul M N)
  strut_track k := byUp (a.grid.strut_track k)

/-- The zone `U` on the thin wire is fresh for the booth. -/
abbrev frosty (U : z.C.Zone z.w) := a.b.Fresh (w := a.tinwire) U

theorem n_eq : (a.b.room a.tinwire).n = a.top := tin_edge _
theorem d_eq : (a.b.room a.tinwire).d = z.den := tin_edge _

theorem contained {U : z.C.Zone z.w} (d : z.den ≤ U) (n : U ≤ a.top) :
    (a.b.room a.tinwire).Has U := ⟨by rw [d_eq]; exact d, by rw [n_eq]; exact n⟩

theorem cold_v (x) : a.frosty (z.v x) :=
  ⟨a.contained (z.den_le x) (a.bounded.v_le x),a.funds.v x⟩

/-- The paper on the chassis whose vertex zones are the low images of the zones `z.v x`. -/
abbrev paper : Liner true a.chassis where
  v x := a.b.ice _ (a.cold_v x)
  legal_v := by legal
  le _ := bot_le

/-- The sheets formed from the chassis and the paper. -/
abbrev sheets : Sheets true := ⟨a.chassis,a.paper⟩

theorem hit_v (x) : a.b.pale.Hit (z.v x) (a.sheets.v x) :=
  a.b.hit_ice (a.cold_v x)

/-- The grid action on the new sheets obtained from the grid motor. -/
abbrev lineup : GridAction a.sheets where
  toGridMotor := a.motor
  den_img M := by simp only [show a.sheets.den = ⊥ from rfl, Zone.image_bot,le_refl]
  image_strut h k w d := (a.hit_v _).carries _ (a.hit_v _) (a.grid.image_strut h k w d)

end Ask

end OAI.NumberTheory.EllipticRank.Low
