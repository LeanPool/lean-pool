/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Polynomial

/-! # Nonnegative polynomial mixtures on the Gaussian plane -/

public section

namespace Lieb.Deletion

open MeasureTheory Finset

/-- A polynomial function in the two complex coordinates. -/
@[expose] def Regular (f : Plane → ℂ) : Prop := ∃ s c, f = poly s c

namespace Regular

theorem affine (a b c : ℂ) : Regular (fun w => a + w.1*b + w.2*c) := by
  let s : Finset Index := {(0,0),(1,0),(0,1)}
  let h : Index → ℂ := fun i => if i.1 = 1 then b else if i.2 = 1 then c else a
  refine ⟨s, h, ?_⟩
  funext w
  simp [poly, power, s, h]
  ring

theorem one : Regular (fun _ => 1) := by simpa using affine 1 0 0

theorem expansion {α : Type} (t : Finset α) (e : α → Index) (a : α → ℂ) :
    Regular (fun w => ∑ i ∈ t, a i * power (e i) w) := by
  refine ⟨t.image e, (fun j => ∑ i ∈ t with e i = j, a i), ?_⟩
  funext w
  rw [poly, ← sum_fiberwise_of_maps_to (s := t) (t := t.image e) (g := e)
    (fun i hi => mem_image_of_mem e hi) (fun i => a i * power (e i) w)]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem mul {f g : Plane → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun w => f w * g w) := by
  obtain ⟨s,c,rfl⟩ := hf
  obtain ⟨t,d,rfl⟩ := hg
  have h := expansion (s ×ˢ t) (fun i => i.1+i.2) (fun i => c i.1 * d i.2)
  have he (w : Plane) : poly s c w * poly t d w =
      ∑ i ∈ s ×ˢ t, c i.1 * d i.2 * power (i.1+i.2) w := by
    rw [poly, poly, sum_mul, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [power_add]; ring
  simp_rw [he]
  exact h

end Regular

theorem mixture {ι : Type} {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (s : Finset ι)
    (P : ι → Plane → ℂ) (hP : ∀ i, Regular (P i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : Plane → ℂ} (hf : Regular f) :
    let F := fun w => (∏ i ∈ s, (a+b*‖P i w‖^2)) * (‖f w‖^2 * kernel z w)
    Integrable F noise ∧ 0 ≤ ∫ w, F w ∂noise := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨s,c,rfl⟩ := hf
    simpa using polynomial_nonneg hz hu s c
  | @insert i s hi ih =>
    let W := fun w => ∏ j ∈ s, (a+b*‖P j w‖^2)
    let A := fun (g : Plane → ℂ) w => W w * (‖g w‖^2 * kernel z w)
    have he (w : Plane) : (∏ j ∈ insert i s, (a+b*‖P j w‖^2)) * (‖f w‖^2 * kernel z w) =
        a * A f w + b * A (fun v => P i v * f v) w := by
      rw [prod_insert hi]
      simp only [A, W, norm_mul]
      ring
    dsimp only
    simp_rw [he]
    have hf' := ih hf
    have hg' := ih ((hP i).mul hf)
    have h₁ : Integrable (fun w => a*A f w) noise := hf'.1.const_mul _
    have h₂ : Integrable (fun w => b*A (fun v => P i v * f v) w) noise := hg'.1.const_mul _
    refine ⟨h₁.add h₂, ?_⟩
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    exact add_nonneg (mul_nonneg ha hf'.2) (mul_nonneg hb hg'.2)

theorem product_nonneg {ι : Type} {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (s : Finset ι)
    (P : ι → Plane → ℂ) (hP : ∀ i, Regular (P i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ∫ w, (∏ i ∈ s, (a+b*‖P i w‖^2)) * kernel z w ∂noise := by
  simpa using (mixture hz hu s P hP ha hb Regular.one).2

end Lieb.Deletion
