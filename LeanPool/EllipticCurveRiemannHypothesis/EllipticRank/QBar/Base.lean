/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Bar
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Weight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Quotient bars and gauges -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA HX Growth

/-- Reduction data at a single depth. -/
structure QBar (G : Scale) (P : NSA.Obj.{0}) (labels : HFinset P) (D : G.R) (sigX : Sig G) where
  /-- Cold -/
  C : HX G sigX
  /-- Hot -/
  H : HX G sigX
  [rolls : H.Rolls]
  /-- The legal reduction taking a zone of the cold complex `C` to a zone of `H` for label `p`. -/
  red (p : P) {A} (U : C.Zone A) : H.Zone A
  legal_red : Legal (@red)
  depth_nonneg : 0 ≤ D
  free_red {p} (hp : p ∈ labels) {A} (U : C.Zone A) :
    (red p U).obj.Free D U.dim
  red_off {p} (hp : p ∉ labels) {A} (U : C.Zone A) :
    red p U = ⊥
  red_carries (p) {A B} (U : C.Zone A) (f : sigX.Arr A B) (V : C.Zone B) :
    U.image f ≤ V → (red p U).image f ≤ red p V

attribute [instance] QBar.rolls
attribute [legal] QBar.legal_red

/-- Add a height theory on the cold side, also budgeting rebates at reductions:
for a knob image, any lost length (reducing first, then taking image) can
be charged as a height rebate in the grading inequality with fee. -/
structure QGauge (G : Scale) (P : NSA.Obj.{0}) (labels : HFinset P) [G.Light labels]
    (D : G.R) (sigX : Sig G) extends QBar G P labels D sigX where
  /-- The nonnegative fee `δ` allowed in the grading inequality. -/
  δ : G.R
  δ_nonneg : 0 ≤ δ
  /-- The nonnegative Lipschitz constant bounding height changes in terms of leaks. -/
  lip : G.R
  lip_nonneg : 0 ≤ lip

  /-- The height in `G.R` of a zone of the cold complex. -/
  ht {A} (U : C.Zone A) : G.R
  ht_isWeight : IsWeight (@ht)
  ht_change {A} (U V : C.Zone A) :
    ht U ≤ ht V + lip * (U.leak V + V.leak U)
  /-- Grading with rebate -/
  ht_grade {A B} (U : C.Zone A) (f : sigX.Arr A B) :
    ht (U.ker f) + ht (U.image f) +
      Scale.sumOn labels (fun p => D * (U.image f).dim - ((red p U).image f).dim) ≤
    (1 + δ) * ht U

@[legal] theorem QGauge.legal_ht {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P}
    [G.Light labels] {D sigX} (q : QGauge G P labels D sigX) :
    Legal (@QGauge.ht _ _ _ _ _ _ q) := q.ht_isWeight.isLegal

end OAI.NumberTheory.RankCircuits
