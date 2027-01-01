/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/SpectralOU.lean
-/

public import LeanPool.GaussianFourthMoment.WienerChaos

/-!
# The spectral Poincaré inequality for a product of standard Gaussian measures

For `F` in `L²(γ^ι)`, where `ι` is finite and `γ^ι` is the product of standard Gaussian measures,
this file bounds the variance of `F` by the sum over multi-indices `a` of the degree of `a` times
the squared Hermite coefficient of `F`, when this sum converges.

## Main declarations

* `ProbabilityTheory.hasSum_wienerChaosProj_of_summable_deg`: the same sum, grouped by chaos order.
* `ProbabilityTheory.variance_le_tsum_multiIndexDeg_mul_norm_repr_sq`: the Poincaré inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal lp

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### Spectral Poincaré Inequality -/

section SpectralPoincare

variable {ι : Type*} [Fintype ι]

private lemma hasSum_fiber_multiIndex {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {g : (ι → ℕ) → E} {s : E} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n, g a) s := by
  refine (hg.tsum_fiberwise multiIndexDeg).congr_fun fun n ↦ ?_
  have hsub : multiIndexDeg ⁻¹' ({n} : Set ℕ) = (multiIndexFiber ι n : Set (ι → ℕ)) := by
    ext a; simp
  rw [tsum_congr_set_coe g hsub]; exact (Finset.tsum_subtype (multiIndexFiber ι n) g).symm

/-- Grouping the real Dirichlet energy series by chaos degree `n + 1`. -/
theorem hasSum_wienerChaosProj_of_summable_deg {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2)
      (∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := by
  have hfib := hasSum_fiber_multiIndex hsum.hasSum
  have hcongr : (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) =
      fun n : ℕ ↦ (n : ℝ) * ‖wienerChaosProj ι n F‖ ^ 2 := by
    ext n; rw [norm_wienerChaosProj_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg : multiIndexDeg a = n := by simpa using ha
    rw [hdeg]
  rw [hcongr] at hfib
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hfib

/-- **Spectral Poincaré inequality**: whenever `fun a ↦ |a| * ‖repr F a‖ ^ 2` is summable,
`Var[F; γ^ι] ≤ ∑' a, |a| * ‖repr F a‖ ^ 2`. -/
theorem variance_le_tsum_multiIndexDeg_mul_norm_repr_sq {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    Var[F; γ[ι]] ≤
      ∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by
  have hvar_hasSum : HasSum (fun n : ℕ ↦ ‖wienerChaosProj ι (n + 1) F‖ ^ 2) (Var[F; γ[ι]]) := by
    rw [variance_eq_tsum_norm_wienerChaosProj_succ_sq]
    exact ((summable_norm_wienerChaosProj_sq F).comp_injective (add_left_injective 1)).hasSum
  refine hasSum_le (fun n ↦ ?_) hvar_hasSum (hasSum_wienerChaosProj_of_summable_deg hsum)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact (one_mul (‖wienerChaosProj ι (n + 1) F‖ ^ 2)).symm.trans_le
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

end SpectralPoincare

end ProbabilityTheory
