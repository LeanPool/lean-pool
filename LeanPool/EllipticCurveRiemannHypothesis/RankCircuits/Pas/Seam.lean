/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Cab
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # The PAS estimates for a cabin -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF

namespace Assembly.Cab
variable {z : Archive} (F : Cab z)

/-- The collection of estimates for glides and moves of a cabin, including a group law and sharp
upper bounds. -/
structure PAS : Prop where
/-- Group law through `Q 1300`, including wide slots. -/
compose {s : Slot} {p : HParam} {x y : ℝˢ}
   (hs : s.Good gS) (hp : NS p)
   (hx : x ≼ₐ[Q 20000000] 1) (hy : y ≼ₐ[Q 20000000] 1) :
   (F.glide s x • F.move s y p).nd (F.move s (x+y) p) ≺ₐ[z.main.G.res (Q 1300)] 1
/-- Sharp upper. -/
upper {s : Slot} {p q : HParam}
   (hs : s.Good gS) (narrow : s.ell ≺ 1)
   (hp : NS p) (hq : NS q) :
   (F.orbit s p).nd (F.orbit s q) ≤ₐ[2] z.main.G.res (HParam.ρ (std z.rankR) p q)
/-- Monotonicity for thickening the same band. -/
thicker {s t : Slot} {p q : HParam}
   (hs : s.Good gS) (ht : t.Good gS) (ha : s.a = t.a) (hb : s.b = t.b)
   (narrow : s.ell ≺ 1) (thicker : s.t ≤ t.t)
   (hp : NS p) (hq : NS q) :
   (F.orbit s p).nd (F.orbit s q) ≤ₐ[2] (F.orbit t p).nd (F.orbit t q)

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
