/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedCY

/-! # Gradient changes between nested harmonic replacements -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}

variable {b w : F} {H L : ℝ}

theorem cy_difference (Y : h.HasCYBound d R C) (hr : 0 < r) (j : r ≤ R)
    (p : 0 < M + N)
    (i : ∀ᵐ x ∂μ.restrict (ball o (r / 2)), |D.j a x| ≤ M)
    (k : ∀ᵐ x ∂μ.restrict (ball o (r / 2)), |D.j b x| ≤ N)
    (e : ∀ φ, D.Test (ball o (r / 2)) φ → D.energy a φ = D.energy b φ) :
    ∀ᵐ x ∂μ.restrict (ball o (r/4)), √(h.formGamma d (a - b) x) ≤ 3*(M+N)*(C/(r/4)) := by
  apply h.bounded_cy d Y (by positivity) (by linarith) p
  · rw [show 2*(r/4) = r/2 by ring,map_sub]
    filter_upwards [i,k,ae_restrict_of_ae (Lp.coeFn_sub (D.j a) (D.j b))] with x hx hy he
    rw [he,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  rw [show 2*(r/4) = r/2 by ring]
  intro φ hφ
  simp [e φ hφ]

variable (hC : 0 ≤ C) (Y : h.HasCYBound d R C)
include hC Y
theorem cy_step (hs : 0 < s) (j : s ≤ R) (p : 0 < H) (q : 0 < N)
    (i : ∀ᵐ x ∂μ.restrict (ball o s), |D.j w x| ≤ H * s ^ 2 * N)
    (k : ∀ᵐ x ∂μ.restrict (ball o (s / 2)), |D.j b x| ≤ H * (s / 2) ^ 2 * N)
    (e : ∀ φ, D.Test (ball o (s / 2)) φ → D.energy w φ = D.energy a φ)
    (f : ∀ φ, D.Test (ball o (s / 2 / 2)) φ → D.energy b φ = D.energy a φ)
    (g : ∀ᵐ x ∂μ.restrict (ball o (s / 4)),
      √(h.formGamma d (a - w) x) ≤ L + 96 * H * C * N * (r - s)) :
    ∀ᵐ x ∂μ.restrict (ball o (s / 2 / 4)),
      √(h.formGamma d (a - b) x) ≤ L + 96 * H * C * N * (r - s / 2) := by
  have t : ∀ φ, D.Test (ball o (s / 2 / 2)) φ → D.energy w φ = D.energy b φ := by
    intro φ hφ
    rw [f _ hφ]
    obtain ⟨S,hS,l,u⟩ := hφ
    exact e _ ⟨S,hS,l.trans (ball_subset_ball (by linarith)),u⟩
  have z := h.cy_difference d Y (half_pos hs) (by linarith)
    (show 0 < H*s^2*N + H*(s/2)^2*N by positivity)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) i)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) k) t
  filter_upwards [z,ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith)) g,ae_restrict_of_ae (h.formGamma_add d (a-w) (w-b))]
    with x hx hy hz
  rw [show (a-w)+(w-b) = a - b by abel] at hz
  refine hz.trans ((add_le_add hy hx).trans ?_)
  rw [show 3*(H*s^2*N + H*(s/2)^2*N)*(C/(s / 2 / 4)) = 30*H * C * N*s by field_simp; ring]
  linarith [show 0 ≤ H * C * N*s by positivity]

end
end LiYau.FormData.IsDirichlet
