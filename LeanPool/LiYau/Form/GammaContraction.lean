/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CoreOrder
public import LeanPool.LiYau.Form.TestContraction
public import LeanPool.LiYau.Form.LocalLinear

/-! # Pointwise contraction and the absolute-value rule -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {u v : F} {φ : ℝ → ℝ} {M : ℝ}

theorem formGamma_contraction (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (e : ∀ᵐ x ∂μ, D.j v x = φ (D.j u x)) :
    h.formGamma d v ≤ᵐ[μ] h.formGamma d u := by
  have b : ∀ᵐ x ∂μ, |D.j u x| ≤ |M|+1 :=
    hu.mono fun _ hx => hx.trans (by linarith [le_abs_self M])
  have c : ∀ᵐ x ∂μ, |D.j v x| ≤ |M|+1 := by
    filter_upwards [b,e] with x hx he
    rw [he]
    exact le_trans (by simpa [Real.dist_eq,p] using l.dist_le_mul (D.j u x) 0) hx
  obtain ⟨w,hw,_⟩ := h.bounded_square u (by positivity) b
  obtain ⟨z,hz,_⟩ := h.bounded_square v (by positivity) c
  apply h.core_order (h.formGamma_integrable d _) (h.formGamma_integrable d _)
    (h.formGamma_nonneg d _) (h.formGamma_nonneg d _)
  intro k hk
  rw [h.formGamma_test d c hz k (h.coreMul_ae c k),
    h.formGamma_test d b hw k (h.coreMul_ae b k)]
  refine h.energy_test_le l p hw e hz ?_ (h.coreMul_ae c k) (h.coreMul_ae b k)
  filter_upwards [h.coreLift_ae k] with x hx
  rw [hx]
  exact CompactlySupportedContinuousMap.le_def.mp hk x

end
end LiYau.FormData.IsDirichlet
