/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Adaptive
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Diagonal

/-! # Averaging a deterministic shift over a complex Gaussian -/

public section
namespace Lieb.Shift
open Real Finset Matrix MeasureTheory Lieb.Frame Response Phase
open scoped ComplexOrder

variable {n : ℕ}

/-- Integrability and the expected value of a function under product complex Gaussian measure. -/
structure Average (F : (Fin n → ℂ) → ℝ) (v : ℝ) : Prop where
  integ : Integrable F (stdComplexGaussian (Fin n))
  eq : ∫ z, F z ∂stdComplexGaussian (Fin n) = v

namespace Average
variable {F G : (Fin n → ℂ) → ℝ} {u v : ℝ}

theorem sub (hf : Average F u) (hg : Average G v) :
    Average (fun z => F z - G z) (u-v) :=
  ⟨hf.integ.sub hg.integ, by rw [integral_sub hf.integ hg.integ,hf.eq,hg.eq]⟩

theorem mul (hf : Average F u) (a : ℝ) : Average (fun z => a * F z) (a*u) :=
  ⟨hf.integ.const_mul a,by rw [integral_const_mul,hf.eq]⟩

theorem sum {f : Fin n → (Fin n → ℂ) → ℝ} {g : Fin n → ℝ} (h : ∀ i, Average (f i) (g i)) :
    Average (fun z => ∑ i, f i z) (∑ i, g i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).integ),by
    rw [integral_finsetSum _ (fun i _ => (h i).integ)]
    exact sum_congr rfl fun i _ => (h i).eq⟩

theorem bound (hf : Average F u) (hg : Average G v) {a b : ℝ} (h : ∀ z, a - F z + G z ≤ b) :
    a-u+v ≤ b := by
  have he := integral_mono (((integrable_const a).sub hf.integ).add hg.integ)
    (integrable_const b) h
  change (∫ z, a-F z+G z ∂stdComplexGaussian (Fin n)) ≤ _ at he
  have hi : Integrable (fun z => a-F z) (stdComplexGaussian (Fin n)) :=
    (integrable_const a).sub hf.integ
  rw [integral_add hi hg.integ,
    integral_sub (integrable_const a) hf.integ,hf.eq,hg.eq] at he
  simpa using he

theorem linear (w : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun z : ℂ => g (a*energy w*‖z‖^2)) stdComplexGaussianOne)
    (hm : Mean (fun x => g (a*energy w*x)) u) :
    Average (fun z => g (‖(↑(√a):ℂ)*(w ⬝ᵥ z)‖^2)) u := by
  let f := fun z : ℂ => g (‖(↑(√a):ℂ)*z‖^2)
  have hf : Measurable f := by unfold f; fun_prop
  have he (z : ℂ) : f ((↑(√(∑ i, ‖w i‖^2)):ℂ)*z) = g (a*energy w*‖z‖^2) := by
    unfold f
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt ha,
      Real.sq_sqrt (show 0 ≤ ∑ i, ‖w i‖^2 from energy_nonneg w), ← mul_assoc]
    rfl
  change Average (fun z => f (∑ i, w i*z i)) _
  constructor
  · rw [integrable_comp_linear_iff w hf]
    simp_rw [he]
    exact hi
  · rw [integral_comp_linear w hf]
    simp_rw [he]
    rw [Scalar.radial_sq (fun x => g (a*energy w*x))]
    exact hm.value

theorem squared (w : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Average (fun z => ‖(↑(√a):ℂ)*(w ⬝ᵥ z)‖^2) (a*energy w) := by
  refine linear w ha (g := id) measurable_id
    (integrable_normSq_stdComplexGaussianOne.const_mul _) ?_
  simpa using Mean.linear.mul (a*energy w)

theorem gain (w : Fin n → ℂ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Average (fun z => max (f (‖(↑(√a):ℂ)*(w ⬝ᵥ z)‖^2) - c) 0) (ψ c (a*energy w)) := by
  have hm : Measurable f := by unfold f; apply Measurable.ite measurableSet_Iic <;> fun_prop
  have hp := mul_nonneg ha (energy_nonneg w)
  refine linear w ha (g := fun x => max (f x-c) 0) (by fun_prop) ?_ (mean_ψ hc hp)
  refine (integrable_normSq_stdComplexGaussianOne.const_mul (a*energy w)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hc).trans (f_le (by positivity))) (by positivity)

theorem loss (w : Fin n → ℂ) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    Average (fun z => max (D-g (‖(↑(√a):ℂ)*(w ⬝ᵥ z)‖^2)/q) 0) (Δ q (a*energy w)) := by
  have hm : Measurable g := by unfold g; apply Measurable.ite measurableSet_Iio <;> fun_prop
  refine linear w ha (g := fun x => max (D-g x/q) 0) (by fun_prop) ?_ (mean_Δ hq _)
  refine (integrable_const D).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg (g_pos _) hq.le)) (by norm_num [D])

end Average
end Lieb.Shift
