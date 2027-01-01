/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Fee.Studio

/-! # Choice of near points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}

variable {Z : Pin → V.Pt} {w : Weights}

/-- Approximate optimality. -/
def Chooses (g : Scale) (L : Loss V) (w : Weights) (Z : Pin → V.Pt) (X : V.Pt) : Prop :=
  ∀ Y, L X + fid w Z X ≤ₐ[g.v] L Y + fid w Z Y

variable [A.BoxCompact]

theorem chooses_of (h : L X + fid w Z X ≤ₐ[g.v] L.optimum w Z) :
    Chooses g L w Z X :=
  fun Y => by rtrop only [h,L.optimum_le w Z Y]

theorem chooses_prox : Chooses g L w Z (L.prox w Z) :=
  chooses_of (by unfold optimum; rtrop)

namespace Chooses

variable (h : Chooses g L w Z X)
include h

theorem transfer (x : M X ≤ₐ[g.v] L X)
    (m : L (M.prox w Z) ≤ₐ[g.v] M (M.prox w Z)) :
    Chooses g M w Z X :=
  chooses_of (by unfold optimum; rtrop only [x,m,h (M.prox w Z)])

theorem near : X.Near g (L.prox w Z) :=
  Pt.Near.symm (by rtrop only [L.gap w Z X,h (L.prox w Z)])

theorem gap (d : g.Mod (X.d Y).val) :
    L X + fid w Z X + X.d Y ^ 2 / 2 ≤ₐ[g.v] L Y + fid w Z Y := by
  xrtrop only [L.gap w Z Y,h (L.prox w Z),h.near.d_sq (.refl _) d]

end Chooses

end OAI.NumberTheory.RankCircuits.Arena.Loss
