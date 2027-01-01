/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaQuadratic

/-! # Pointwise triangle and reverse triangle inequalities -/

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

theorem sqrt_quad_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (q : ∀ t : ℝ, 0 ≤ b * (t*t) + (c-a-b) * t + a) :
    Real.sqrt c ≤ Real.sqrt a + Real.sqrt b ∧
    (Real.sqrt c - Real.sqrt a)^2 ≤ b := by
  have k := discrim_le_zero q
  unfold discrim at k
  have aa := Real.sq_sqrt ha
  have bb := Real.sq_sqrt hb
  have cc := Real.sq_sqrt hc
  constructor
  · have s : c-a-b ≤ 2*Real.sqrt a*Real.sqrt b := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,aa,bb]
      nlinarith
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  · have s : c+a-b ≤ 2*Real.sqrt a*Real.sqrt c := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,aa,cc]
      nlinarith
    nlinarith

include d
theorem gammaCore_bounds (f g : D.coreSpace) :
    ∀ᵐ x ∂μ, Real.sqrt (h.gammaCore (f+g) x) ≤
      Real.sqrt (h.gammaCore f x) + Real.sqrt (h.gammaCore g x) ∧
      (Real.sqrt (h.gammaCore (f+g) x) - Real.sqrt (h.gammaCore f x))^2 ≤ h.gammaCore g x := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [ae_all_iff.mpr (fun n => h.gammaCore_quad d f g (s n))] with x hx
  apply sqrt_quad_bounds (h.gammaCore_nonneg _ _) (h.gammaCore_nonneg _ _) (h.gammaCore_nonneg _ _)
  let a := h.gammaCore f x
  let b := h.gammaCore g x
  let c := h.gammaCore (f+g) x
  have e : IsClosed {t : ℝ | 0 ≤ b*(t*t) + (c-a-b)*t + a} :=
    isClosed_le continuous_const (by fun_prop)
  intro t
  refine closure_minimal ?_ e (TopologicalSpace.denseRange_denseSeq ℝ t)
  rintro _ ⟨n,rfl⟩
  have p := h.gammaCore_nonneg (f + s n • g) x
  rw [hx] at p
  change 0 ≤ b * (s n * s n) + (c-a-b) * s n + a
  dsimp [a,b,c]
  linarith

theorem gammaCore_diff (f g : D.coreSpace) :
    ∀ᵐ x ∂μ, (Real.sqrt (h.gammaCore f x) - Real.sqrt (h.gammaCore g x))^2 ≤
      h.gammaCore (f-g) x := by
  filter_upwards [h.gammaCore_bounds d g (f-g)] with x hx
  rw [show g + (f-g) = f by abel] at hx
  exact hx.2

end
end LiYau.FormData.IsDirichlet
