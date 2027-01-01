/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Delta.Circle
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.LensProjection

/-! # Ribbon energy along the circle family -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Room
open NSA Growth Pas HX HX.Obj

variable {z : Station} {g : Scale} {H : Slot} {p : HPrime} {e : ℕˢ}
variable (h : z.Room g H p e)

local notation "φ" => z.vl H p e
local notation "push" => Hom.Surjective.push (f:=φ) (z.vl_surjective H p e)

variable (A B : (z.Y H p .canon).Flag)

/-- The energy under `h.circle x` between the pushed flags of `A` and `B`. -/
def ribbon (x : ℝˢ) : z.G.R :=
  (h.circle x).energy (push A) (push B)

@[legal] theorem legal_ribbon : Legal (h.ribbon A B) := by unfold ribbon; legal

lemma jump :
    h.ribbon A B H.b - h.ribbon A B H.a = (push A).chordSq (push B) := by
  unfold ribbon
  rw [h.circle_on.right,h.circle_on.left,Hom.energy_id,Hom.energy_zero,sub_zero]

/-- The pushed flag of `A` is fired at scale `g` for the circle family. -/
def ignited : Prop := h.circle.Fired g (push A)

variable {A B} (u : h.ignited A) (v : h.ignited B)
include u v

variable {t s : Slot} (r : t.RadSub H)
include r

lemma step :
    h.ribbon A B t.b - h.ribbon A B t.a =ₐ[z.G.res g.v]
      ((φ).comp ((z.radY H p .canon).slice t.a t.b)).energy A B := by
  rw [← h.slice_through, ← Hom.energy_comp _ (z.vl_surjective ..)]
  unfold ignited at u v
  exact RadialView.energy_increment h.circle_on (by trop only [h.gu]) u v r.cell.1 t.lt.le

variable {k : ℕˢ} (q : z.Pairing s t p k)
include q

lemma inner (fare : z.fare p e ≤ₐ[z.sharp.v] hitCost' s t p k) :
    h.ribbon A B t.b - h.ribbon A B t.a ≤ₐ[z.G.res g.v]
      (z.hiOn s t H p).energy A B := by
  refine (h.step u v r).le.trans (.of_le (Hom.energy_le ?_ _ _))
  intro i x hx
  rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker,vl_ker]
  exact (z.highProjection q h.live r).lower fare (Hom.mem_image.mpr ⟨x,hx,rfl⟩)

lemma outer (fare : hitCost s t p k ≤ₐ[z.sharp.v] z.fare p e) :
    (z.hiOn s t H p).energy A B ≤ₐ[z.G.res g.v]
      h.ribbon A B t.b - h.ribbon A B t.a := by
  refine (AlmostLE.of_le (Hom.energy_le ?_ _ _)).trans (h.step u v r).symm.le
  intro i x hx
  rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker,vl_ker] at hx
  have P := z.highProjection q h.live r
  rw [← P.slice,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
  exact P.upper fare hx

end OAI.NumberTheory.RankCircuits.Square.Station.Room
