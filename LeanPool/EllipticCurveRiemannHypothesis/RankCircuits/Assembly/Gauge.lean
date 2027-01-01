/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Height
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Capped
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Grab
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.ViewMove

/-! # Gauge estimates -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}

/-- Pairs of points (not flags) at normalized volume. `charge` bound
for normalized negative degree of binary-ish gate. `miss` tolerance
for truncated d₁ (at any specified cutoff) after transport by graph isomorphism.
Gate itself agrees with graph (indicator) in normalized d₁ through infinitesimal. -/
def Gauge (a : w.Bundle V V') (P Q : V.unitView.Pt) (miss charge : ℝ) :=
  ∀ k : ℝ, 0 < k → ∃ (u : V.Aut) (Z : (V ×ₕ V).Flag),
    Capped ((V.unitView.act u P).gap Q (G.ofReal k)) miss ∧
    Z.Within 0 1 ∧
    Z.d₁ u.graph.flag / V.volumeUnit ≺ 1 ∧
    Capped (-(a ×ᵥ a).dg Z / V.volumeUnit) charge

end Assembly
end OAI.NumberTheory.RankCircuits
