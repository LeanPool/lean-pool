/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LeanPool.LiYau.Book.Glued

/-! # Method of images for the book -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

/-- The Euclidean heat kernel evaluated between two points of a flat page. -/
def bell (t : ℝ) (u v : Flat d) := gaussian d t (dist v u ^ 2)
/-- The reflection coefficient between a source page and a destination page. -/
def R (i j : Fin N) : ℝ := 2/(N:ℝ) - if i = j then 1 else 0
/-- The same-page Gaussian and the weighted Gaussian from the reflected source. -/
def imageSum (i j : Fin N) (t : ℝ) (u v : Flat d) :=
  (if i = j then bell t u v else 0) + R i j * bell t (mirror u) v

theorem image_eq (t : ℝ) (i j : Fin N) (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    heat t (put i u a) (put j v b) = imageSum i j t u v := by
  rw [heat,put_dist,put_flat,put_flat]
  by_cases e : i = j
  · simp [e,imageSum,R,bell,reflect]; ring
  simp [imageSum,R,bell,reflect,e,Ne.symm e]
  ring

theorem kernel_image (t : ℝ) (i j : Fin N) (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    kernel t i u.ofLp j v.ofLp = imageSum i j t u v :=
  (heat_put i j t a b).symm.trans (image_eq t i j a b)

theorem bell_smooth (t : ℝ) (u : Flat d) : ContDiff ℝ ⊤ (bell t u) := by
  unfold bell gaussian
  simp only [dist_eq_norm]
  exact contDiff_const.mul
    ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const _).exp)

theorem image_smooth (t : ℝ) (u : Flat d) (i j : Fin N) : ContDiff ℝ ⊤ (imageSum i j t u) := by
  unfold imageSum
  have b := bell_smooth t u
  have c := bell_smooth t (mirror u)
  by_cases e : i = j
  · simp only [e,ite_true]
    exact b.add (contDiff_const.mul c)
  simp only [e,ite_false,zero_add]
  exact contDiff_const.mul c

end
end LiYau.Book
