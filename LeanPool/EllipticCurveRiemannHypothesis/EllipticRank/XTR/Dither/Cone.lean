/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Residue
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.DimPi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Step
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RAvg
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.NSA

/-! # Cone parameters of a tilt -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

open scoped Classical in
/-- Step width. -/
structure Tilt (G : Scale) where
  /-- The step width `b`, a hypernatural number at least one and valid at scale `G`. -/
  b : ℕˢ
  mod : G.Mod b
  one : 1 ≤ b

namespace Tilt
variable (t : Tilt G)

open scoped Classical in
/-- The natural number `t.b + t.b * t.b`. -/
def m := t.b + t.b*t.b
open scoped Classical in
/-- The finite type `HFin t.m` of rows. -/
abbrev Row := HFin t.m
open scoped Classical in
/-- The finite type `HFin (2 * t.m)` of columns. -/
abbrev Col := HFin (2*t.m)

open scoped Classical in
/-- The element `G.res t.b` of `G.R`. -/
def B : G.R := G.res t.b
open scoped Classical in
/-- The element `G.res t.m` of `G.R`. -/
def M : G.R := G.res t.m

open scoped Classical in
theorem mod_m : G.Mod t.m := by unfold m; xrtrop +cash only [t.mod]

open scoped Classical in
instance : G.Small (HFin t.b) := Scale.small_hFin t.mod
open scoped Classical in
instance : G.Small t.Row := Scale.small_hFin t.mod_m
open scoped Classical in
instance : G.Small t.Col := Scale.small_hFin (by xrtrop +cash only [t.mod_m])

open scoped Classical in
theorem B_pos : 0 < t.B := by unfold B; xrtrop +cash only [t.mod,t.one]
open scoped Classical in
theorem M_pos : 0 < t.M := by unfold M m; xrtrop +cash only [t.mod,t.one]
open scoped Classical in
theorem MB : t.M = t.B + t.B*t.B := by unfold B M m; xrtrop +cash only [t.mod]

end Tilt

open scoped Classical in
/-- A legal rank profile with controlled increments. -/
theorem cone (t : Tilt G)
    (r : ℕˢ → ℕˢ → G.R) (hr : Legal r)
    (D e : G.R) (he : 0 ≤ e)
    (lo : ∀ i j, 0 ≤ r i j)
    (cap : ∀ j, r t.m j ≤ r t.m (2 * t.m))
    (inc : ∀ i < t.m, ∀ j, 0 ≤ r (i + 1) j - r i j ∧ r (i + 1) j - r i j ≤ D)
    (step : ∀ i < t.m, ∀ j < 2 * t.m,
      D / 2 - e + (r (i + 1) j - r i j) / 2 ≤
        (r (i + 1) (j + 1) - r i (j + 1)) + (r (i + 1) (j + 1) - r (i + 1) j)) :
    t.M * (D - 2*e) - 4*t.B*D ≤ r t.m (2*t.m) := by
  let R (i : ℕˢ) := Scale.sum (fun j : HFin t.b => r (t.b+i) (2*i+hval j))
  have lR : Legal R := by unfold R; legal
  let c := t.B * (D - 2*e) - 3*D
  have drift (i) (hi : i < t.b*t.b) : c ≤ R (i+1) - R i := by
    have u : t.b + i < t.m := by exact add_lt_add_right hi _
    let v (j : ℕˢ) := r (t.b+i+1) (2*i+j) - r (t.b+i) (2*i+j)
    let w (j : ℕˢ) := v j * 3/2 + v (j+1)
    have lw : Legal w := by unfold w v; legal
    have vb (j) : 0 ≤ v j ∧ v j ≤ D := inc _ u _
    have wb : w t.b - w 0 ≤ 3*D := by
      unfold w
      trop only [vb 0,vb (0+1),vb t.b,vb (t.b+1)]
    have o : t.B = G.res (hcard (HFin t.b)) := by rw [hcard_hFin]; rfl
    suffices t.B * (D - 2*e) ≤ R (i+1) - R i + (w t.b - w 0) by
      unfold c
      trop only [wb,this]
    rw [o, ← lw.sum_step]
    unfold R
    focus_sum
    intro j
    have zj : 2*i+hval j+1 < 2*t.m := by
      unfold Tilt.m
      standardize with hi
      norm_num; omega
    have yj : 2*i+hval j < 2*t.m := by standardize with zj; omega
    unfold w v
    rw [← add_assoc t.b, show 2*(i+1)+hval j = 2*i+hval j+1+1 by ring]
    simp only [← add_assoc]
    trop only [step _ u _ yj, step _ u _ zj]
  have := Scale.small_hFin (show G.Mod (↑(t.b*t.b)) by xrtrop +cash only [t.mod])
  have o : t.B*t.B = G.res (hcard (HFin (t.b*t.b))) := by
    rw [hcard_hFin]
    unfold Tilt.B
    xrtrop +cash only [t.mod]
  have diag : t.B*t.B*c ≤ R (t.b*t.b) - R 0 := by
    rw [o, ← lR.sum_step]
    focus_sum
    intro i
    rw [one_mul]
    exact drift (hval i) (by standardize; exact i.isLt)
  have low : t.B*t.B*c ≤ t.B * r t.m (2*t.m) := by
    apply diag.trans
    rw [show t.B = G.res (hcard (HFin t.b)) by rw [hcard_hFin]; rfl]
    unfold R
    focus_sum
    intro j
    rw [one_mul]
    exact sub_le_self _ (lo ..) |>.trans (cap _)
  rw [t.MB]
  have h := (mul_le_mul_iff_right₀ t.B_pos).mp
    ((mul_assoc t.B t.B c) ▸ low)
  unfold c at h
  nlinarith only [h,mul_nonneg t.B_pos.le he]

end OAI.NumberTheory.RankCircuits.XTR.Dither
