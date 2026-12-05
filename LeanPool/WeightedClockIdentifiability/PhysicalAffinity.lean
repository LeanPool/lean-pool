/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CliqueTreeInverse
public import LeanPool.WeightedClockIdentifiability.CycleAffinity

/-! The precision/hidden-rate convention is derived from the actual killed
generator. Clock cancellation is applied to physical rates, with no assumed
rate/precision relation. Target precision-entry identification remains a
separate observation/completion objective. -/

@[expose] public section

namespace CXS6106n.PhysicalAffinity
open Matrix
noncomputable section
variable {H ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι]

/-- The inverse killed matrix with rows scaled by their return rates. -/
def green (r : H → ℝ) (k : Matrix H H ℝ) : Matrix H H ℝ :=
  diagonal r * (PrincipalInverse.killedMatrix r k)⁻¹

theorem return_diagonal_inverse (r : H → ℝ) (hr : ∀ i, 0 < r i) :
    (diagonal r)⁻¹ = diagonal (fun i => (r i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j; simp [ne_of_gt (hr i)]
  · simp [Matrix.diagonal, hij]

theorem rate_from_precision (r : H → ℝ) (k : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hk : ∀ i j, i ≠ j → 0 ≤ k i j)
    (i j : H) (hij : i ≠ j) :
    k i j = -(green r k)⁻¹ j i / (1 / r i) := by
  rw [green, CliqueTreeInverse.killedMatrix_star_inverse r k hr hk,
    return_diagonal_inverse r hr, mul_diagonal]
  simp only [PrincipalInverse.killedMatrix, ite_eq_right hij.symm, neg_mul, neg_neg]
  field_simp [ne_of_gt (hr i)]

theorem physical_precision_affinity (r : H → ℝ) (k : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hk : ∀ i j, i ≠ j → 0 ≤ k i j)
    (v : ι → H) (σ : Equiv.Perm ι) (hne : ∀ i, v i ≠ v (σ i))
    (hf : ∀ i, 0 < k (v i) (v (σ i)))
    (hb : ∀ i, 0 < k (v (σ i)) (v i)) :
    CycleAffinity.affinity v σ k = Real.log
      (∏ i, (green r k)⁻¹ (v (σ i)) (v i) / (green r k)⁻¹ (v i) (v (σ i))) := by
  let P : Matrix H H ℝ := (green r k)⁻¹
  apply CycleAffinity.precision_affinity v σ k P (fun i => 1 / r i)
    (fun i => one_div_ne_zero (ne_of_gt (hr (v i)))) hf hb
  · intro i; exact rate_from_precision r k hr hk _ _ (hne i)
  · intro i; exact rate_from_precision r k hr hk _ _ (hne i).symm

/-- Two positive physical models with equal target precision entries have
equal actual logarithmic affinity, even when their return clocks differ. -/
theorem target_precision_determines_affinity (r r' : H → ℝ)
    (k k' : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (hk : ∀ i j, i ≠ j → 0 ≤ k i j) (hk' : ∀ i j, i ≠ j → 0 ≤ k' i j)
    (v : ι → H) (σ : Equiv.Perm ι) (hne : ∀ i, v i ≠ v (σ i))
    (hf : ∀ i, 0 < k (v i) (v (σ i)))
    (hb : ∀ i, 0 < k (v (σ i)) (v i))
    (hf' : ∀ i, 0 < k' (v i) (v (σ i)))
    (hb' : ∀ i, 0 < k' (v (σ i)) (v i))
    (he : ∀ i, (green r k)⁻¹ (v i) (v (σ i)) = (green r' k')⁻¹ (v i) (v (σ i)))
    (her : ∀ i, (green r k)⁻¹ (v (σ i)) (v i) = (green r' k')⁻¹ (v (σ i)) (v i)) :
    CycleAffinity.affinity v σ k = CycleAffinity.affinity v σ k' := by
  rw [physical_precision_affinity r k hr hk v σ hne hf hb,
    physical_precision_affinity r' k' hr' hk' v σ hne hf' hb']
  simp_rw [he,her]

end
end CXS6106n.PhysicalAffinity
