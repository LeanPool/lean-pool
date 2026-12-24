/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Dilation
public import LeanPool.LiYau.Vector.AdjointLocal

/-! # Covariance of divergence under a dilation with constant Jacobian -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}
variable {K : Set X} {r b C h θ : ℝ}
variable {φ ψ : X → X} {a δ M : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {ρ : X → ℝ}

/-- Dilation of a volume by a constant factor. The value of the factor
will cancel when comparing the two divergence functions. -/
def ConstantJacobian (μ : Measure X) (φ : X → X) :=
  ∃ b : ℝ, ∀ f : X → ℝ, Continuous f →
    (∫ x, f (φ x) ∂μ) = b * ∫ x, f x ∂μ

omit [Fintype ι] in
theorem Scales.adjoint {F : X ≃ₜ X} (d : Scales V F a)
    (j : ConstantJacobian μ F) (s : ContMDiff I I ∞ F.symm) (i : ι)
    (c : CMDiff ∞ ρ) (h : Adjoint μ (V i) ρ) (x : X) :
    ρ x = a * ρ (F x) := by
  obtain ⟨b,l⟩ := j
  have P' : AdjointOn μ (V i) univ ρ := ⟨fun y _ => c y,fun f p k _ => h.2 f p k⟩
  have Q : AdjointOn μ (V i) univ (fun y => a * ρ (F y)) := by
    refine ⟨fun y _ => contMDiffAt_const.mul ((c _).comp _ (d.smooth y)),?_⟩
    intro f p k _
    let g := f ∘ F.symm
    have r : CMDiff ∞ g := p.comp s
    have e : f = g ∘ F := by ext; simp [g]
    have z (y : X) : horizontal (V i) f y = a * horizontal (V i) g (F y) := by
      conv_lhs => rw [e]
      exact d.first i (r _)
    simp_rw [z]
    rw [integral_const_mul,l _ (horizontal_continuous _ r),h.2 g r (k.comp_homeomorph _)]
    have w := l (fun x => ρ x * g x) (h.1.mul r.continuous)
    rw [← w,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp [g,mul_assoc])
  exact P'.overlap Q isOpen_univ isOpen_univ (show x ∈ univ ∩ univ from ⟨trivial,trivial⟩)

end VectorForm
end
end LiYau
