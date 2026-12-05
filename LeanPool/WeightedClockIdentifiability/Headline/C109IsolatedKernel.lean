/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedIncidence
public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleProjection

/-! The exact left-kernel rows and cycle projection of the isolated seed. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109IsolatedKernel

open C109CycleReduction C109IsolatedRates C109IsolatedIncidence

/-- The left-kernel rows in (B14), with the last reverse rate equal to one. -/
noncomputable def kernelRows (n : ℕ) : Matrix (Fin 2) (Control n) ℝ :=
  fun s e ↦ match e with
  | .inl i => if s = 0 then ![chordForward n / returnA n, -1 / returnB n, 1] i
      else ![eps n / returnA n, -tau (n + 1) / returnB n, 0] i
  | .inr i => if s = 0 then 0 else tau i.val

/-- The two known incidence-cycle columns. -/
def cycleColumns (n : ℕ) : Matrix (Control n) (Fin 2) ℝ := Matrix.of fun e s ↦ cycle s e

private theorem weighted_path_telescopes (n : ℕ) (x : Vertex n → ℝ) :
    (∑ i : Path n, tau i.val * (-forward n i.val * x i.castSucc + x i.succ)) =
      -eps n * x 0 + tau (n + 1) * x (Fin.last (n + 2)) := by
  let u : Vertex n → ℝ := fun i ↦
    (if i.val = 0 then eps n else tau (i.val - 1)) * x i
  have hterm (i : Path n) :
      tau i.val * (-forward n i.val * x i.castSucc + x i.succ) =
        u i.succ - u i.castSucc := by
    have h₁ : u i.succ = tau i.val * x i.succ := by simp [u]
    have h₂ : u i.castSucc = tau i.val * forward n i.val * x i.castSucc := by
      by_cases hz : i.val = 0
      · have hi : i = 0 := Fin.ext hz
        subst i
        simp [u, tau, forward]
      · have hi : i.val = (i.val - 1) + 1 := by omega
        have hτ : tau i.val * forward n i.val = tau (i.val - 1) := by
          nth_rw 1 2 [hi]
          exact tau_step n (i.val - 1)
        simp only [u, Fin.val_castSucc, hz, ite_false, hτ]
    rw [h₁, h₂]
    ring
  have htel : (∑ i : Path n, (u i.succ - u i.castSucc)) = u (Fin.last (n + 2)) - u 0 := by
    have h₁ := Fin.sum_univ_succ u
    have h₂ := Fin.sum_univ_castSucc u
    rw [Finset.sum_sub_distrib]
    linarith only [h₁, h₂]
  simp_rw [hterm]
  rw [htel]
  simp [u]
  ring

/-- The two explicit rows annihilate the physical controlled rate map. -/
theorem kernelRows_annihilate (n : ℕ) : kernelRows n * rateRows n = 0 := by
  have h₀ (z : Control n → ℝ) : (kernelRows n *ᵥ z) 0 =
      chordForward n / returnA n * z a + (-1 / returnB n) * z b + z c := by
    simp [kernelRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  have h₁ (z : Control n → ℝ) : (kernelRows n *ᵥ z) 1 =
      eps n / returnA n * z a + (-tau (n + 1) / returnB n) * z b +
        (∑ i : Path n, tau i.val * z (path i)) := by
    simp [kernelRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, zero_mulVec]
  funext s
  fin_cases s
  · change (kernelRows n *ᵥ (rateRows n *ᵥ x)) 0 = 0
    rw [h₀, rate_mul_a, rate_mul_b, rate_mul_c]
    field_simp [ne_of_gt (returnA_pos n), ne_of_gt (returnB_pos n)]
    ring
  · change (kernelRows n *ᵥ (rateRows n *ᵥ x)) 1 = 0
    simp only [h₁, rate_mul_a, rate_mul_b, rate_mul_path, weighted_path_telescopes]
    field_simp [ne_of_gt (returnA_pos n), ne_of_gt (returnB_pos n)]
    ring

/-- Positive coefficient whose negative is the first kernel row on the anchor cycle. -/
noncomputable def Astar (n : ℕ) : ℝ := 1 + chordForward n / returnA n + 1 / returnB n
/-- Positive coefficient whose negative is the second kernel row on the anchor cycle. -/
noncomputable def Bstar (n : ℕ) : ℝ := eps n / returnA n + tau (n + 1) / returnB n
/-- Sum of the path weights in the second left-kernel row. -/
noncomputable def tauTotal (n : ℕ) : ℝ := ∑ i : Path n, tau i.val

/-- The small cycle product is the literal matrix in (B15). -/
theorem kernel_cycle_product (n : ℕ) :
    kernelRows n * cycleColumns n = !![-Astar n, -1; -Bstar n, tauTotal n] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, kernelRows, cycleColumns,
      cycle, Astar, Bstar, tauTotal] <;> ring

theorem cycle_product_det_neg (n : ℕ) : (kernelRows n * cycleColumns n).det < 0 := by
  have ha : 0 < Astar n := by
    unfold Astar
    positivity [returnA_pos n, returnB_pos n, chordForward_pos n]
  have hb : 0 < Bstar n := by
    unfold Bstar
    positivity [returnA_pos n, returnB_pos n, eps_pos n, tau_pos (n + 1)]
  have ht : 0 ≤ tauTotal n := Finset.sum_nonneg (fun i _ ↦ (tau_pos i.val).le)
  rw [kernel_cycle_product, Matrix.det_fin_two_of]
  linarith only [mul_nonneg ha.le ht, hb]

/-- The concrete isolated killed generator is nonsingular and its transfer
is the complementary cycle projection of (B13). -/
theorem isolated_projection (n : ℕ) :
    IsUnit (incidence n * rateRows n) ∧
      1 - rateRows n * (incidence n * rateRows n)⁻¹ * incidence n =
        cycleColumns n * (kernelRows n * cycleColumns n)⁻¹ * kernelRows n :=
  C109CycleProjection.transfer_complement (incidence n) (rateRows n)
    (cycleColumns n) (kernelRows n) (rate_mul_injective n) (incidence_kernel n)
    (kernelRows_annihilate n) (isUnit_iff_ne_zero.mpr (ne_of_lt (cycle_product_det_neg n)))

end C109IsolatedKernel

end
