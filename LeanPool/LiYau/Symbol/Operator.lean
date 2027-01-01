/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Mixed

/-! # The divergence operator defined by a smooth density and a smooth symbol -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s

open Classical in
/-- The diffusion operator defined by the negative adjoint of the symbol gradient. -/
def operator (f : X → ℝ) : X → ℝ :=
  if c : CMDiff ∞ f then -(s.adjoint (A.grad c)).choose else 0

theorem op_smooth (c : CMDiff ∞ f) : CMDiff ∞ (A.operator s f) := by
  rw [operator,dite_eq_left c]
  exact (s.adjoint (A.grad c)).choose_spec.1.neg

theorem op_adjoint (c : CMDiff ∞ f) : Adjoint μ (A.grad c) (-(A.operator s f)) := by
  rw [operator,dite_eq_left c,neg_neg]
  exact (s.adjoint (A.grad c)).choose_spec.2

theorem op_parts (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g) :
    (∫ x, A.pair f g x ∂μ) = -(∫ x, A.operator s f x * g x ∂μ) := by
  change (∫ x, VectorForm.horizontal (A.grad c) g x ∂μ) = _
  rw [(A.op_adjoint s c).2 _ d k]
  simp only [Pi.neg_apply,neg_mul,integral_neg]

theorem op_local {U : Set X} (o : IsOpen U) (i : x ∈ U) (c : CMDiff ∞ f)
    (d : CMDiff ∞ g) (r : ∀ b : X → ℝ, CMDiff ∞ b → HasCompactSupport b → tsupport b ⊆ U →
      (∫ x, A.pair f b x ∂μ) = ∫ x, g x * b x ∂μ) :
    A.operator s f x = -g x := by
  have := s.locallyFinite
  have := s.full
  have v : AdjointOn μ (A.grad c) univ (-(A.operator s f)) :=
    ⟨fun y _ => (A.op_smooth s c).neg y,fun b e k _ => (A.op_adjoint s c).2 b e k⟩
  have w : AdjointOn μ (A.grad c) U g := ⟨fun y _ => d y,r⟩
  exact neg_eq_iff_eq_neg.mp (v.overlap w isOpen_univ o ⟨mem_univ x,i⟩)

end DiffusionSymbol
end
end LiYau
