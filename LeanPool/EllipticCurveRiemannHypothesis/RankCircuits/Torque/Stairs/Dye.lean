/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Cold
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Teeth
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Home

/-! # Images of suffixes and ramps under dyeing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj

namespace Curve.Bundle.Spec
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  {f : X ⟶ₕ Y} {f' : X' p ⟶ₕ Y' p}
  [W.Sound]

lemma ker_saturates (hf : a.Spec b p f f')
    (h : f.Surjective) (h' : f'.Surjective) :
    a.red p f.ker = f'.ker := by
  apply Sub.eq_of_le_of_dim_ge
  · rw [←Hom.preimage_bot f',←Hom.image_le]
    refine (hf.red_image _).trans ?_
    have : f.image f.ker = ⊥ := eq_bot_iff.mpr (Hom.image_le.mpr le_rfl)
    rw [this,b.red_bot hf.mem]
  · rw [ker_dim h',a.dim_red hf.mem,ker_dim h,a.dim_hot hf.mem,b.dim_hot hf.mem,mul_sub]

end Curve.Bundle.Spec

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s : Slot} {p : HPrime} {m : Mode}
  (hs : z.Live s) (hp : z.Has p)

/-- The image of the ramp flag `z.rampX s` under `dyHome` at `p` and `m`. -/
abbrev rampY (s) (p) (m) := z.dyHome s p m (z.rampX s)

include hs hp

lemma paint_resKer {t} (e : t ≤ s) :
    z.paint s p .canon (z.res s t).ker = (z.resY s t p .canon).ker :=
  (z.home_spec_res hs e hp z.valid_canon).ker_saturates
    (z.res_surj hs e) (z.resY_surj_canon hs e hp)

lemma paint_suffix (r) : z.paint s p .canon (z.suffixX s r) = z.suffixY s p .canon r :=
  z.paint_resKer hs hp (s.thin_le r)

lemma rampY_cut (x : ℝˢ) : (z.rampY s p m).cut x =
    z.paint s p m (z.res s (z.notch s (z.teeth s (point z.G x)))).ker := by
  rw [rampY,z.cut_dyHome m hp,z.rampX_cut hs]

lemma rampY_fly {A} (h : z.Flies s p .canon .canon A) :
    (z.rampY s p .canon).Via (z.fly s p .canon .canon A) (z.rampY s p .canon) := by
  intro x;rw [z.rampY_cut hs hp,z.paint_resKer hs hp (z.notch_le ..)]
  exact z.fly_tailY hs hp z.valid_canon z.valid_canon h _

end Station
end OAI.NumberTheory.RankCircuits.Square
