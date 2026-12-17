/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Thin
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogGain

/-! # Scalar gains in the two Gaussian shifts at frame cap 15/4 -/

public section
namespace Lieb.Response
open Real MeasureTheory Set

@[expose] noncomputable def κ : ℝ := 1221/10000
@[expose] noncomputable def θ : ℝ := 268/1000
@[expose] noncomputable def D : ℝ := 51/100
@[expose] noncomputable def a : ℝ := 926/100
@[expose] noncomputable def p : ℝ := 1014/1000
@[expose] noncomputable def b : ℝ := ((1-θ)*a + θ*p)/(15/4)
@[expose] noncomputable def α : ℝ := κ*(θ+(1-θ)*D^2)
@[expose] noncomputable def L (q : ℝ) := 2*κ*q*(15/4-q)

@[expose] noncomputable def f (u : ℝ) :=
  if u ≤ 2 then 303/1000*u+21/1000*u^2 else 69/100+log (u/2)

@[expose] noncomputable def g (u : ℝ) := if u < 2 then 3/5-u/4 else 0

@[expose] noncomputable def ψ (c U : ℝ) :=
  ∫ x in Ioi (0:ℝ), max (f (U*x)-c) 0 * exp (-x)

@[expose] noncomputable def Δ (q U : ℝ) :=
  ∫ x in Ioi (0:ℝ), max (D-g (U*x)/q) 0 * exp (-x)

/-- The scalar condition of the retained shift estimate. -/
@[expose] def Condition : Prop :=
  ∀ x q : ℝ, 0 ≤ x → 0 < q → q ≤ 1 →
    ((q = 1 ∧ x ≤ 14/100) ∨ x*q = 59/100 - (59/100-14/100)*q) →
    b*x*q + α * (Frame.ratio q ^ 2 - 1) * q * (15/4-q) ≤
      (1-θ) * (ψ 0 (a*x) - D*L q*Δ q (a*x)) + θ*ψ (L q) (p*x) + log (Phase.retention q)

end Lieb.Response
