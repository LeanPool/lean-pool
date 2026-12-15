/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Fine.Tensor

/-!
# Orders of Hellinger costs

Bounds for abundant and scarce classes of survey letters.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace C185Fine

/-- The two alternatives on a cell of the complementary bucket.  The first
branch needs only the lower bound implied by a positive common leading term;
the second allows a common fourth-order coefficient equal to zero. -/
def OrdinaryOrder (s u v : ℕ → ℝ) : Prop :=
  (∃ j : ℕ, j < 4 ∧ ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ᶠ t in atTop, a * s t ^ j ≤ u t ∧ |u t-v t| ≤ C * s t ^ 4) ∨
  (∃ β : ℝ, Tendsto (fun t => u t/s t^4) atTop (𝓝 β) ∧
    Tendsto (fun t => v t/s t^4) atTop (𝓝 β))

private theorem cost_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost u v * u ≤ (u-v)^2 := by
  have f : (Real.sqrt u - Real.sqrt v)*(Real.sqrt u+Real.sqrt v) = u-v := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h : u ≤ (Real.sqrt u + Real.sqrt v)^2 := by
    nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hv,mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  rw [← f,mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem abundant_cost_bound {s u v a C : ℝ} {j : ℕ}
    (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hj : j ≤ 4)
    (hlo : a * s ^ j ≤ u) (hd : |u - v| ≤ C * s ^ 4) :
    cost u v / s^4 ≤ C^2/a * s^(4-j) := by
  have h0 : 0 ≤ cost u v := sq_nonneg _
  have h1 := (mul_le_mul_of_nonneg_left hlo h0).trans (cost_mul_le hu hv)
  have h2 : (u-v)^2 ≤ (C*s^4)^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (u-v)) hd 2)
  have hh := h1.trans h2
  apply (div_le_iff₀ (pow_pos hs 4)).mpr
  apply (le_of_mul_le_mul_right _ (show 0 < a*s^j by positivity))
  calc
    _ ≤ (C*s^4)^2 := hh
    _ = C^2/a * s^(4-j)*s^4*(a*s^j) := by
      have poweq : s^(4-j)*s^j=s^4 := by rw [← pow_add,Nat.sub_add_cancel hj]
      field_simp
      linear_combination - C^2*poweq

theorem cell_cost_vanishes {s u v : ℕ → ℝ} (hs : ∀ t, 0 < s t)
    (hlim : Tendsto s atTop (𝓝 0)) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (ord : OrdinaryOrder s u v) :
    Tendsto (fun t => cost (u t) (v t)/s t^4) atTop (𝓝 0) := by
  rcases ord with ⟨j,hj,a,C,ha,_,bound⟩ | ⟨β,h1,h2⟩
  · have hpow : Tendsto (fun t => s t^(4-j)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : 4-j ≠ 0)] using hlim.pow (4-j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hpow.const_mul (C^2/a))
    · exact Eventually.of_forall fun t => div_nonneg (sq_nonneg _) (pow_nonneg (hs t).le 4)
    · filter_upwards [bound] with t ht
      exact abundant_cost_bound (hs t) (hu t) (hv t) ha hj.le ht.1 ht.2
  · have ht := ((h1.sqrt).sub h2.sqrt).pow 2
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0)] at ht
    refine ht.congr' (Eventually.of_forall fun t => ?_)
    rw [Real.sqrt_div (hu t), Real.sqrt_div (hv t), ← sub_div, div_pow,
      Real.sq_sqrt (pow_nonneg (hs t).le 4)]
    rfl

end C185Fine
