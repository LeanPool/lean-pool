/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: trim to key identities.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Flicker
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Independent
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Brine

/-! # The two side coordinates of a glimpsed room -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf Bands
open scoped Rack

private theorem salt_boil_eq {E : EC.Env} {n : ℕˢ} [NeZero n]
    (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    salt x σ = boil (fun p => saltCost σ (x p)) := rfl

theorem Log.eq {x y : ℝˢ} (p : 0 < x) (q : 0 < y) (h : hlog x = hlog y) : x = y :=
  le_antisymm ((Log.le p q).mp h.le) ((Log.le q p).mp h.ge)

variable {E : EC.Env} (a : Schema E) (o : ReadPerm E) (r : Row)

/-- The first coordinate of the glimpse of the permuted packet along the chart arm. -/
@[internal] def westEar : Packet E ⟶ᵢ HZMod (sideN E (rowLevel r)) :=
  opack fun p => ifst (glimpse E r (chartArm a r) (o p))

/-- The second coordinate of the glimpse of the permuted packet along the chart arm. -/
@[internal] def eastEar : Packet E ⟶ᵢ HZMod (sideN E (rowLevel r)) :=
  opack fun p => isnd (glimpse E r (chartArm a r) (o p))

theorem side_run {i : Level} {x : Packet E ⟶ᵢ HZMod (sideN E i)} (w : hUniform x) :
    Run x (heightN E i) :=
  ⟨by standardize; rfl,w,by rw [side_cast]; trop⟩

theorem ears_spec :
    (∀ σ p y, pairCost σ (shadow E r (chartArm a r) (o p) y) =
      saltCost σ (westEar a o r p) (ifst y) + saltCost σ (eastEar a o r p) (isnd y)) ∧
    hIndep (westEar a o r) (eastEar a o r) ∧
    hSame (Leaf.joint (westEar a o r) (eastEar a o r)) (letterAt o r) ∧
    Run (westEar a o r) (heightN E (rowLevel r)) ∧
    Run (eastEar a o r) (heightN E (rowLevel r)) := by
  apply And.imp id
    (And.imp id (And.imp id (And.imp side_run side_run)))
  have u := letter_uniform o r
  standardize with u
  have w := u.comp (Uniform.equiv (a r).toEquiv)
  exact ⟨fun _ _ _ => rfl, Indep.of_uniform w,
    ⟨fun _ _ h => congrArg (a r) h,fun _ _ h => (a r).injective h⟩,
    w.comp Uniform.fst, w.comp Uniform.snd⟩

theorem listen_brine (t : ℝˢ) :
    listenKeys a o r t =
      jointKeys (brine (westEar a o r) (trialP E r t)) (brine (eastEar a o r) (trialP E r t)) := by
  apply arr_ext; intro n
  rw [listen_boil,jointKeys_val,brine_val,brine_val,salt_boil_eq,salt_boil_eq,
      boil_prod _ _ (by legal) (by legal)]
  apply congrArg boil
  funext p y
  rw [rowCost,show rowSD E r t (stamp n) =
      widthSD (sideN E (rowLevel r)) (trialP E r t - stamp n) by
    apply Log.eq (by trop) (by trop)
    rw [rowSD_trial,widthSD_log,side_cast]]
  exact (ears_spec ..).1 _ _ _

theorem trial_middle {t : ℝˢ} (h : |t| ≤ clockCap) :
    Middle E (heightN E (rowLevel r)) (trialP E r t) := by
  unfold trialP
  trop [visible_log E r h,price_small E r h,price_log E r t]

end OAI.NumberTheory.RankCircuits.Ramp
