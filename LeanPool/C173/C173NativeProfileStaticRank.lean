/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileInitialHermite
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # The two actual initial marginal score donors separate the positive trap and quartic axes -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

namespace C173.Call47
open StaticEq30 RootDensity
open Call38 (PairGraph Site pairStiffness)

/-- Original unscaled, centered initial marginal score for the
degree-d positive site energy in the native shifted kernel. -/
def nativeInitialConditionalScore (G : PairGraph) (α κ T : ℝ) (d : ℕ) (y : ℝ) : ℝ :=
  (∫ x, ∑ i : Site, (x i)^d ∂initialReference G α κ T) -
    (∫ x, ∑ i : Site, (x i)^d ∂scalarKernel G α κ T y)

/-- Coordinate power sums have finite moments under the exact harmonic
initial Gibbs law, not a replacement scalar law. -/
theorem nativeInitialPowerSum_integrable (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (d : ℕ) :
    Integrable (fun x : Site → ℝ ↦ ∑ i, (x i)^d) (initialReference G α κ T) := by
  let : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hK : (pairStiffness G α κ).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ
  apply integrable_finsetSum univ
  intro i _
  apply memLp_one_iff_integrable.1
  change MemLp _ 1 (gibbsMeasure 0 0 (pairStiffness G α κ) T)
  simpa only [Nat.cast_one] using
    harmonic_gibbs_coordinate_pow_memLp (pairStiffness G α κ) hK hT i d 1 (by decide)

/-- The actual initial marginal donor is integrable under the original
harmonic bright measure. -/
theorem nativeInitialConditionalScore_integrable (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (d : ℕ) :
    Integrable (nativeInitialConditionalScore G α κ T d) (observedReference G α κ T) := by
  let : IsProbabilityMeasure (observedReference G α κ T) := by
    rw [observedReference_eq_gaussian G hα hκ hT]
    infer_instance
  apply (integrable_const _).sub
  exact (integrate_scalarKernel_eq_initial G hα hκ hT (by fun_prop)
    (nativeInitialPowerSum_integrable G hα hκ hT d)).1

/-- The native scalar initial score donors of degrees two and four can
vanish in linear combination only with zero coefficients. This is
verified under the positive-variance physical observed reference. -/
theorem nativeInitialConditionalScores_independent (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (b₂ b₄ : ℝ)
    (h : (fun y ↦ b₂ * nativeInitialConditionalScore G α κ T 2 y +
      b₄ * nativeInitialConditionalScore G α κ T 4 y) =ᵐ[observedReference G α κ T] 0) :
    b₂ = 0 ∧ b₄ = 0 := by
  let Q := initialReference G α κ T
  let c₂ := ∫ x, ∑ i : Site, (x i)^2 ∂Q
  let c₄ := ∫ x, ∑ i : Site, (x i)^4 ∂Q
  obtain ⟨p₀,p₁,h₂⟩ := nativeInitialConditionalQuadratic_leading G hα hκ hT
  obtain ⟨q₀,q₁,q₂,q₃,h₄⟩ := nativeInitialConditionalQuartic_leading G hα hκ hT
  let L (y : ℝ) := b₂*(c₂-(16*(y/16)^2+p₁*(y/16)+p₀))+
    b₄*(c₄-(16*(y/16)^4+q₃*(y/16)^3+q₂*(y/16)^2+q₁*(y/16)+q₀))
  have hL : L =ᵐ[observedReference G α κ T] 0 := by
    filter_upwards [h] with y hy
    exact (show L y = b₂*nativeInitialConditionalScore G α κ T 2 y +
      b₄*nativeInitialConditionalScore G α κ T 4 y by
        simp only [L,c₂,c₄,Q,nativeInitialConditionalScore,h₂,h₄]).trans hy
  have hVar : Real.toNNReal (16*T/α) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hLeb : (volume : Measure ℝ) ≪ observedReference G α κ T := by
    rw [observedReference_eq_gaussian G hα hκ hT]
    exact gaussianReal_absolutelyContinuous' 0 hVar
  have hLt : Continuous L := by unfold L; fun_prop
  have hW := Measure.eq_of_ae_eq (hLeb.ae_eq hL) hLt (continuous_const (y := (0:ℝ)))
  have hAt (y : ℝ) : L y = 0 := congrFun hW y
  have h0 := hAt 0
  have h16 := hAt 16
  have h32 := hAt 32
  have h48 := hAt 48
  have h64 := hAt 64
  norm_num [L] at h0 h16 h32 h48 h64
  have hb₄ : b₄ = 0 := by
    linear_combination (-1/384:ℝ)*(h64-4*h48+6*h32-4*h16+h0)
  refine ⟨?_,hb₄⟩
  rw [hb₄] at h0 h16 h32
  simp only [zero_mul,add_zero] at h0 h16 h32
  linear_combination (-1/32:ℝ)*(h32-2*h16+h0)

end C173.Call47
