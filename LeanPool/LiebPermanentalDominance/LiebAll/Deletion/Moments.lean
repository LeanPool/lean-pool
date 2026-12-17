/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Edges
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick

/-! # Orthogonality for two Gaussian coordinates -/

public section

namespace Lieb.Deletion

open MeasureTheory Finset
open scoped ComplexConjugate

/-- The two independent complex coordinates in the deletion argument. -/
abbrev Plane := ℂ × ℂ

/-- The product standard Gaussian measure of the two distinguished coordinates. -/
@[expose] noncomputable def noise := stdComplexGaussianOne.prod stdComplexGaussianOne

/-- A monomial in the two distinguished directions. -/
@[expose] noncomputable def power (i : Index) (w : Plane) := w.1 ^ i.1 * w.2 ^ i.2

/-- A finite holomorphic polynomial in two coordinates. -/
@[expose] noncomputable def poly (s : Finset Index) (c : Index → ℂ) (w : Plane) :=
  ∑ i ∈ s, c i * power i w

theorem power_add (i j : Index) (w : Plane) :
    power (i+j) w = power i w * power j w := by
  simp only [power, Prod.fst_add, Prod.snd_add, pow_add]
  ring

/-- The mixed monomial integral, including its integrability assertion. -/
theorem orthogonal (i j : Index) :
    Integrable (fun w => power i w * conj (power j w)) noise ∧
    ∫ w, power i w * conj (power j w) ∂noise =
      if i = j then (weight i : ℂ) else 0 := by
  let f (a b : ℕ) := fun z : ℂ => z^a * conj z^b
  have he (w : Plane) : power i w * conj (power j w) = f i.1 j.1 w.1 * f i.2 j.2 w.2 := by
    simp only [power, f, map_mul, map_pow]
    ring
  simp_rw [he]
  constructor
  · exact (integrable_pow_mul_conj_pow_stdComplexGaussianOne _ _).mul_prod
      (integrable_pow_mul_conj_pow_stdComplexGaussianOne _ _)
  · rw [noise, integral_prod_mul]
    unfold f
    rw [integral_pow_mul_conj_pow_stdComplexGaussianOne,
      integral_pow_mul_conj_pow_stdComplexGaussianOne]
    by_cases h : i.1 = j.1
    · by_cases h' : i.2 = j.2
      · rw [ite_eq_left (Prod.ext h h'), ite_eq_left h, ite_eq_left h']
        simp [weight]
      · have hne : i ≠ j := fun e => h' (congrArg Prod.snd e)
        simp [h', hne]
    · have hne : i ≠ j := fun e => h (congrArg Prod.fst e)
      simp [h, hne]

/-- One term of the squared monomial expansion with its left and right degree shifts. -/
@[expose] noncomputable def mixedTerm (c : Index → ℂ) (a b i j : Index) (w : Plane) :=
  (c i * conj (c j)) * (power (i+a) w * conj (power (j+b) w))

theorem mixed_expand (s : Finset Index) (c : Index → ℂ) (a b : Index) (w : Plane) :
    ((‖poly s c w‖^2 : ℝ) : ℂ) * (power a w * conj (power b w)) =
      ∑ i ∈ s, ∑ j ∈ s, mixedTerm c a b i j w := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, poly, map_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [mixedTerm, power_add, map_mul]
  ring

theorem mixed (s : Finset Index) (c : Index → ℂ) (a b : Index) :
    let f := fun w => ‖poly s c w‖^2 * (power a w * conj (power b w)).re
    Integrable f noise ∧ ∫ w, f w ∂noise =
      ∑ i ∈ s, ∑ j ∈ s,
        if i+a = j+b then weight (i+a) * (c i * conj (c j)).re else 0 := by
  let F := fun w => ∑ i ∈ s, ∑ j ∈ s, mixedTerm c a b i j w
  have he (w : Plane) : ‖poly s c w‖^2 * (power a w * conj (power b w)).re = (F w).re := by
    rw [show F w = _ from (mixed_expand s c a b w).symm]
    rw [Complex.re_ofReal_mul]
  have hi (i j) : Integrable (mixedTerm c a b i j) noise :=
    (orthogonal (i+a) (j+b)).1.const_mul _
  have h (i) := integrable_finsetSum s fun j _ => hi i j
  have hf : Integrable F noise := integrable_finsetSum s fun i _ => h i
  dsimp only
  simp_rw [he]
  refine ⟨hf.re, ?_⟩
  refine Eq.trans (integral_re hf) ?_
  change (∫ w, F w ∂noise).re = _
  unfold F
  rw [integral_finsetSum _ (fun i _ => h i), Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold mixedTerm
  rw [integral_const_mul, (orthogonal _ _).2]
  split <;> simp [mul_comm]

end Lieb.Deletion
