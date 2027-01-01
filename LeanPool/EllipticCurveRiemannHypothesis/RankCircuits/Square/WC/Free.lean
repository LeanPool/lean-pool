/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.WC.Red
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Bar

/-! # Free reductions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

namespace Curve

/-- Free rolling bars. -/
class IsFree {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
    {t : Roof G}
    (W : Curve C H t) : Prop where
  free_red {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes →
    ∀ U, (a.red p U).Free (G.res t.bar) U.dim

end Curve
namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

export IsFree (free_red)

variable [H.Rolls] [W.Sound] [W.IsFree]

theorem free (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (X' p).Free (G.res t.bar) X.dim := by
  simpa [a.red_top hp] using a.free_red hp ⊤

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
