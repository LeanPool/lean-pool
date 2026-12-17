/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Basic

/-! # Integrals against the exponential distribution -/

public section
namespace Lieb.Response
open MeasureTheory Set Real

/-- Restricts the integrand to the region above the given threshold. -/
@[expose] noncomputable def tail (t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  if t < x then F x else 0

/-- The integrability and prescribed integral of a function against the exponential density. -/
structure Mean (F : ℝ → ℝ) (u : ℝ) : Prop where
  integrable : IntegrableOn (fun x => F x * exp (-x)) (Ioi 0)
  value : (∫ x in Ioi (0:ℝ), F x * exp (-x)) = u

namespace Mean

variable {F G : ℝ → ℝ} {u v t : ℝ}

theorem congr (h : Mean F u) (he : ∀ x, F x = G x) (hv : u = v) : Mean G v :=
  hv ▸ funext he ▸ h

theorem add (h : Mean F u) (g : Mean G v) : Mean (fun x => F x + G x) (u+v) := by
  constructor
  · simp_rw [add_mul]
    exact h.integrable.add g.integrable
  · simp_rw [add_mul]
    rw [integral_add h.integrable g.integrable, h.value, g.value]

theorem sub (h : Mean F u) (g : Mean G v) : Mean (fun x => F x - G x) (u-v) := by
  constructor
  · simp_rw [sub_mul]
    exact h.integrable.sub g.integrable
  · simp_rw [sub_mul]
    rw [integral_sub h.integrable g.integrable, h.value, g.value]

theorem mul (h : Mean F u) (a : ℝ) : Mean (fun x => a * F x) (a*u) := by
  constructor
  · simp_rw [mul_assoc]
    exact h.integrable.const_mul _
  · simp_rw [mul_assoc]
    rw [integral_const_mul, h.value]

theorem mono (h : Mean F u) (g : Mean G v) (he : ∀ x, 0 < x → F x ≤ G x) : u ≤ v := by
  rw [← h.value, ← g.value]
  apply integral_mono_ae h.integrable g.integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_le_mul_of_nonneg_right (he x hx) (exp_pos _).le

theorem shift (ht : 0 ≤ t) (h : Mean (fun x => F (t + x)) u) :
    Mean (tail t F) (u * exp (-t)) := by
  have he : MeasurableEmbedding (fun x => t+x) := (MeasurableEquiv.addLeft t).measurableEmbedding
  have hm := (measurePreserving_add_left volume t).restrict_preimage_emb he (Ioi t)
  rw [show (fun x => t+x) ⁻¹' Ioi t = Ioi 0 by ext x; simp] at hm
  have hi : (fun x => tail t F x * exp (-x)) =
      (Ioi t).indicator (fun x => F x * exp (-x)) := by
    ext x
    simp [tail, indicator, ite_mul]
  have hs : (fun x => F (t+x) * exp (-(t+x))) =
      (fun x => F (t+x) * exp (-x) * exp (-t)) := by
    ext x
    rw [neg_add_rev, exp_add, mul_assoc]
  constructor
  · rw [hi, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ht,
      ← hm.integrable_comp_emb he]
    simp only [Function.comp_def, hs]
    exact h.integrable.mul_const _
  · rw [hi, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left ht, ← hm.integral_comp he, hs, integral_mul_const, h.value]

theorem power (k : ℕ) : Mean (fun x => x^k) k.factorial := by
  refine ⟨Scalar.gamma_integrable k, ?_⟩
  simpa [Scalar.integral, Scalar.kernel] using Scalar.integral_zero k 0

theorem const (a : ℝ) : Mean (fun _ => a) a := by simpa using (power 0).mul a

theorem linear : Mean (fun x => x) 1 := by simpa using power 1

theorem square : Mean (fun x => x^2) 2 := by simpa [Nat.factorial_succ] using power 2

theorem quadratic (a b c : ℝ) :
    Mean (fun x => a+b*x+c*x^2) (a+b+2*c) := by
  exact (((const a).add (linear.mul b)).add (square.mul c)).congr (fun _ => rfl) (by ring)

theorem log_tail (ht : 0 < t) :
    Mean (tail t (fun x => log (x/t))) (Scalar.integral 0 1 t * exp (-t)) := by
  apply shift ht.le
  have h : Mean (fun x => log (t+x)) (log t + Scalar.integral 0 1 t) :=
    ⟨Scalar.log_kernel_integrable ht, Scalar.integral_log_kernel ht⟩
  have he (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : log (t+x) - log t = log ((t+x)/t) :=
    (log_div (add_pos ht hx).ne' ht.ne').symm
  have hg := h.sub (const (log t))
  constructor
  · apply hg.integrable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he _ hx]
  · rw [← add_sub_cancel_left (log t) (Scalar.integral 0 1 t), ← hg.value]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [he _ hx])

end Mean

end Lieb.Response
