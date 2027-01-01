/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Parallel
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Near
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Giant

/-!
Transport of displacement statistics.
OAI.NumberTheory.EllipticRank edit: removed Full-Input applications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

open Arena.Pt
variable {A : Arena topS} {V : A.Obj}

/-- Two pairs of points have matching squared distance and tail distances up to the scale of `g`. -/
structure Echo (g : Scale) (X Y X' Y' : V.Pt) : Prop where
  dsq : (X.d Y).val ^ 2 =ₐ[g.v] (X'.d Y').val ^ 2
  tail (a) : (X.tail Y a).val =ₐ[g.v] (X'.tail Y' a).val
  flip (a) : (Y.tail X a).val =ₐ[g.v] (Y'.tail X' a).val

namespace Echo

variable {g : Scale} {X Y X' Y' X'' Y'' : V.Pt}

theorem refl (X Y : V.Pt) : Echo g X Y X Y := ⟨by trop,by intro; trop,by intro; trop⟩

theorem trans (a : Echo g X Y X' Y') (b : Echo g X' Y' X'' Y'') :
    Echo g X Y X'' Y'' :=
  ⟨by trop [a.dsq,b.dsq],
    fun z => by trop [a.tail z,b.tail z], fun z => by trop [a.flip z,b.flip z]⟩

theorem symm (a : Echo g X Y X' Y') : Echo g X' Y' X Y :=
  ⟨by trop [a.dsq], fun z => by trop [a.tail z], fun z => by trop [a.flip z]⟩

theorem swap (a : Echo g X Y X' Y') : Echo g Y X Y' X' :=
  ⟨by simpa only [d_comm Y X,d_comm Y' X'] using a.dsq,a.flip,a.tail⟩

theorem weaken (a : Echo g X Y X' Y') {k} (h : k ≤ g) :
    Echo k X Y X' Y' :=
  ⟨by trop [a.dsq], fun z => by trop [a.tail z], fun z => by trop [a.flip z]⟩

theorem near (x : X.Near g X') (y : Y.Near g Y') (m : g.Mod (X.d Y).val) :
    Echo g X Y X' Y' :=
  ⟨by rtrop [x.d_sq y m], fun z => by rtrop [x.tail y z], fun z => by rtrop [y.tail x z]⟩

theorem iso (w : V.Iso V) (X Y : V.Pt) :
    Echo g (w X) (w Y) X Y :=
  ⟨by rw [w.d]; trop, fun z => by rw [w.tail]; trop, fun z => by rw [w.tail]; trop⟩

theorem offset (Z : V.Pt)
    (x : X'.Near g (X + Z)) (y : Y'.Near g (Y + Z))
    (m : g.Mod (X.d Y).val)
    (d : (X'.d Y').val ^ 2 =ₐ[g.v] (X.d Y).val ^ 2) :
    Echo g X' Y' X Y :=
  ⟨d,parallel Z x y m d,
    parallel Z y x (by rwa [d_comm]) (by rwa [d_comm,d_comm Y])⟩

end Echo

end OAI.NumberTheory.RankCircuits.Ramp
