/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-! # Budgets of measures and sums -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HMeasure

variable {G g : Scale} {I : NSA.Obj}

theorem budget_reval (μ : HMeasure I) [SlimSupport μ]
    [G.ModMass μ] [g.ModMass μ] {f : I → G.R}
    (b : ∀ i ∈ supp μ, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (reval μ f) := by
  obtain ⟨a,ha⟩ := hf.approxRes_on μ
  have h := reval_approx_on μ (by legal) ha
  have bm := heval_mod μ (G:=g) (f:=ieval a) (by legal)
    (fun i hi => by rtrop only [ha i hi,b i hi])
  rtrop only [h,bm]

theorem budget_sumOn (s : HFinset I)
    [G.Light s] [g.Light s] {f : I → G.R}
    (b : ∀ i ∈ s, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (Scale.sumOn s f) :=
  budget_reval (count s) (by simpa) hf

theorem budget_sum
    [G.Small I] [g.Small I] {f : I → G.R}
    (b : ∀ i, g.Mod (f i))
    (hf : Legal f := by legal) :
    g.Mod (Scale.sum f) :=
  budget_sumOn _ (fun i _ => b i) hf

end OAI.NumberTheory.RankCircuits.Square
