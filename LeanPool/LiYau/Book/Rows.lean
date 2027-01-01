/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Split

/-! # Mass and square integrability of the reflected rows -/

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
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

private theorem section_cont {X : Type*} [TopologicalSpace X] {f : X → X → ℝ}
    (c : Continuous (fun z : X × X => f z.1 z.2)) (x : X) : Continuous (f x) :=
  c.comp (continuous_const.prodMk continuous_id)

theorem row_cont (t : ℝ) (x : Point N d) : Continuous (heat t x) :=
  section_cont (f := heat t) (heat_cont t) x

theorem row_image (t : ℝ) (x : Point N d) (j : Fin N) (a : 0 ≤ v.snd) :
    heat t x (fold j v) = imageSum x.idx j t x.flat v := by
  simpa only [fold,pair_pos j j a,put_self] using image_eq t x.idx j x.nonneg a

theorem row_page (t : ℝ) (x : Point N d) (j : Fin N) :
    heat t x ∘ fold j =ᵐ[half d] imageSum x.idx j t x.flat := by
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with v hv
  exact row_image t x j (show 0 < v.snd from hv).le

theorem row_int (h : 0 < t) (x : Point N d) : Integrable (heat t x) (μ N d) := by
  refine pages_int (row_cont t x).aestronglyMeasurable fun j => ?_
  apply Integrable.congr _ (row_page t x j).symm
  have b := (bell_int h (mirror x.flat)).integrableOn (s := upper d)
  unfold imageSum
  by_cases e : x.idx = j
  · simp only [ite_eq_left e]
    exact (bell_int h x.flat).integrableOn.add (b.const_mul (R x.idx j))
  simp only [e,ite_false,zero_add]
  exact b.const_mul (R x.idx j)

theorem row_mem (h : 0 < t) (x : Point N d) : MemLp (heat t x) 2 (μ N d) := by
  refine pages_mem (row_cont t x).aestronglyMeasurable fun j => ?_
  apply (memLp_congr_ae (row_page t x j)).mpr
  have b := (bell_mem h (mirror x.flat)).restrict (upper d)
  unfold imageSum
  by_cases e : x.idx = j
  · simp only [ite_eq_left e]
    exact ((bell_mem h x.flat).restrict _).add (b.const_mul (R x.idx j))
  simp only [e,ite_false,zero_add]
  exact b.const_mul (R x.idx j)

theorem row_mass (h : 0 < t) (x : Point N d) : (∫ y, heat t x y ∂μ N d) = 1 := by
  rw [unfold_integral x.idx (row_int h x) (bell_int h x.flat).integrableOn
    (fun _ => bell_int h x.flat) (fun _ => EventuallyEq.rfl)]
  · simp only [bell_mass h,mul_one,row_sum]
  intro j
  filter_upwards [row_page t x j] with v hv
  rw [bell_flip]
  exact hv

end
end LiYau.Book
