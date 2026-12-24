/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Gradient
public import LeanPool.LiYau.Book.Image

/-! # Identifying the squared gradient of the logarithm in page coordinates -/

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

theorem heat_fold (i j : Fin N) (t : ℝ) (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    heat t (put i u a) (fold j v) = kernel t i u.ofLp j v.ofLp := by
  rw [fold,pair_pos _ _ b,heat_put]

theorem log_diff (p : 2 ≤ N) (h : 0 < t) (i j : Fin N) (a : 0 ≤ u.snd) (b : v ∈ upper d) :
    DifferentiableAt ℝ (fun z => log (heat t (put i u a) (fold j z))) v := by
  have k := (image_smooth t u i j).differentiable (by simp) v
  have e : 0 < imageSum i j t u v := by
    rw [← image_eq t i j a (show 0 < v.snd from b).le]
    exact heat_pos p h _ _
  apply (k.log e.ne').congr_of_eventuallyEq
  filter_upwards [(upper_open d).mem_nhds b] with z hz
  rw [heat_fold i j t a (show 0 < z.snd from hz).le,kernel_image t i j a
    (show 0 < z.snd from hz).le]

theorem energy_congr {f g : Page d → ℝ} (y : Page d) (p : 0 < y.2)
    (e : ∀ z, 0 < z.2 → f z = g z) : energy f y = energy g y := by
  have i : (fun w => f (w,y.2)) = (fun w => g (w,y.2)) := funext fun _ => e _ p
  have j : (fun s => f (y.1,s)) =ᶠ[𝓝 y.2] (fun s => g (y.1,s)) := by
    filter_upwards [lt_mem_nhds p] with s h
    exact e _ h
  rw [energy,energy,i,j.deriv_eq]

theorem grad_log (p : 2 ≤ N) (h : 0 < t) (i j : Fin N) (a : 0 ≤ u.snd) (b : v ∈ upper d) :
    ‖grad (fun y => log (heat t (put i u a) y)) (fold j v)‖^2 =
      energy (fun z => log (kernel t i u.ofLp j z)) v.ofLp := by
  rw [grad_fold _ _ b]
  refine (energy_gradient (log_diff p h i j a b)).symm.trans ?_
  refine energy_congr _ b (fun z h' => ?_)
  rw [heat_fold i j t a (show 0 ≤ (toLp 2 z).snd from h'.le)]

end
end LiYau.Book
