/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Metric
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Hinge

/-! # Tails of rays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
open NSA Growth HX.Obj HX Lab

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

@[trop_trigger tail2] theorem tail2_nonneg (X Y : E.Ray) (a) : 0 ≤ X.tail2 Y a := by
  pilot E; intro; exact sq_nonneg _

theorem tail2_add (X Y : E.Ray) (a : ℝˢ) (m : G.Mod a) :
    (X + Y).tail2 X (G.res' a m) = Y.tail2 0 (G.res' a m) := by
  pilot E; intro w; stage (X w) (Y w)
  intros; congr 2; ring

theorem tail_diff (X Y Z W : E.Ray) (a) :
    (X.tail2 Y a - Z.tail2 W a)^2 ≤
      (2*(X.tail2 Y a + Z.tail2 W a)) * (2*(X.d2 Z + Y.d2 W)) := by
  apply cs_of_quad; intro t
  pilot E; intro i
  have h : |(X i).tail (Y i) a - (Z i).tail (W i) a| ≤ (X i).d (Z i) + (Y i).d (W i) :=
    (X i).finePt.abs_tail_sub ..
  generalize (X i).tail (Y i) a = x at *
  generalize (Z i).tail (W i) a = y at *
  generalize (X i).d (Z i) = z at *
  generalize (Y i).d (W i) = w at *
  have k : (x-y)^2 ≤ (z+w)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [k,sq_nonneg (z-w),sq_nonneg (t*(x+y)-(x-y)),sq_nonneg (t*(x-y))]

theorem Near.tail {p : G.R} {X Y Z W : E.Ray} {a} (x : X ≈ᵣ[p] Z) (y : Y ≈ᵣ[p] W)
    (m : Z.tail2 W a ≼ₐ[p] 1) :
    X.tail2 Y a =ₐ[p] Z.tail2 W a := by
  trop only [x,y,m,tail_diff X Y Z W a]

/-- Displacement tail when X is (through p) a sum. -/
theorem displacement {p : G.R} {X Y Z : E.Ray} (e : X ≈ᵣ[p] Y + Z)
    {a : ℝˢ} (b : G.Mod a)
    (m : Z.tail2 0 (G.res a) ≼ₐ[p] 1) :
    X.tail2 Y (G.res a) =ₐ[p] Z.tail2 0 (G.res a) := by
  have k : (Y + Z).tail2 Y (G.res a) = Z.tail2 0 (G.res a) := tail2_add Y Z a b
  rw [←k] at m ⊢; exact e.tail (.refl _) m

end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
