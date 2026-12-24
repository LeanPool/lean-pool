/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Moments

/-! # Gaussian integrals of the diagonal and off-diagonal terms -/

public section

namespace Lieb.Deletion

open MeasureTheory Finset
open scoped ComplexConjugate

/-- Both components are needed when adding signed integrands. -/
structure Integral (f : Plane → ℝ) (v : ℝ) : Prop where
  integrable : Integrable f noise
  value : ∫ w, f w ∂noise = v

namespace Integral

variable {f g : Plane → ℝ} {u v : ℝ}

theorem congr (h : Integral f u) (hf : ∀ w, f w = g w) (hu : u = v) : Integral g v :=
  (funext hf : f = g) ▸ hu ▸ h

theorem add (h : Integral f u) (h' : Integral g v) :
    Integral (fun w => f w + g w) (u+v) :=
  ⟨h.integrable.add h'.integrable, by
    rw [integral_add h.integrable h'.integrable, h.value, h'.value]⟩

theorem sub (h : Integral f u) (h' : Integral g v) :
    Integral (fun w => f w - g w) (u-v) :=
  ⟨h.integrable.sub h'.integrable, by
    rw [integral_sub h.integrable h'.integrable, h.value, h'.value]⟩

theorem mul (h : Integral f u) (a : ℝ) : Integral (fun w => a*f w) (a*u) :=
  ⟨h.integrable.const_mul _, by rw [integral_const_mul, h.value]⟩

end Integral

variable (s : Finset Index) (c : Index → ℂ)

theorem diagonal_integral (a b : ℕ) :
    Integral (fun w => ‖poly s c w‖^2 * ((‖w.1‖^2)^a * (‖w.2‖^2)^b))
      (∑ i ∈ s, weight (i+(a,b)) * ‖c i‖^2) := by
  obtain ⟨hi, he⟩ := mixed s c (a,b) (a,b)
  refine (Integral.congr ⟨hi, he⟩ ?_ ?_)
  · intro w
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [power, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm a 2, mul_comm b 2]
  · apply sum_congr rfl
    intro i hi'
    rw [sum_eq_single_of_mem i hi' (fun j _ hij => ite_eq_right
      (fun e => hij (add_right_cancel e).symm)), ite_eq_left rfl, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem off_integral (z : ℝ) :
    Integral (fun w => 2 * leftWeight z * rightWeight z *
        (‖poly s c w‖^2 * (w.1^2 * conj (w.2^2)).re))
      (∑ i ∈ s, ∑ j ∈ s, if Adjacent i j then cross z c i j else 0) := by
  obtain ⟨hi, he⟩ := mixed s c (2,0) (0,2)
  refine (Integral.mul ⟨hi, he⟩ (2*leftWeight z*rightWeight z)).congr ?_ ?_
  · intro w
    simp [power]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have ha : i + ((2,0) : Index) = j + (0,2) ↔ Adjacent i j := by
      simp [Prod.ext_iff, Adjacent]
    simp only [ha, cross, mul_ite, mul_zero, mul_assoc]
    rfl

end Lieb.Deletion
