/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Compass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Grove
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Sessions of a compass and a grove -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

/-- Conditions that the prime of the grove lies in the airspace and the grove is well-formed at `ξ`.
-/
structure Session (R : Compass F ξ ε) (r : Grove) : Prop where
  hp : r.prime ∈ airspace z
  well : r.Well ξ

namespace Compass

variable {s : Slot}
include R

lemma live (h : Sector ξ ε s) : z.main.Live s := by trop [R.tangent]

lemma good (h : Sector ξ ε s) : s.Good (QS 10000) := by trop [R.arc,R.tangent]

lemma lightBar {d : ℝˢ} (h : Size d ε) :
    0 < z.main.G.res d ∧ z.main.G.res d ≤ z.main.G.res z.main.bar := by rtrop [R.tangent]

/-- The cold car of the compass table at a sector. -/
abbrev car (h : Sector ξ ε s) := R.table.cold.car h

end Compass

namespace Session
variable {R} {r : Grove} (S : Session R r)
include S

/-- The hot table entry of the compass for the grove. -/
abbrev hot := R.table.hot r S.hp S.well
/-- The vane of the hot table entry. -/
abbrev vane := S.hot.vane

variable {i j : ℤ} {s t : Slot}

lemma zone : r.Zone := S.well.zone R.arc.2.1
lemma sector (h : r.Tag ε i s) : Sector ξ ε s := h.sector S.well
lemma live (h : r.Tag ε i s) : z.main.Live s := R.live (S.sector h)

lemma pairing (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) :
    z.main.Pairing s t r.p (std (j-i).toNat) :=
  hs.pairing ht ij S.zone (by trop [R.tangent]) z

end Session
end OAI.NumberTheory.RankCircuits.Collision
