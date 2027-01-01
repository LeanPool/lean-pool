/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Semigroup

/-! # Pointwise and energy formulations of the heat kernel inequality -/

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
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {D : FormData μ F} {h : D.IsDirichlet}
open FormData FormData.IsDirichlet
variable {A}

variable [SigmaFinite μ] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {t α β : ℝ}
  (K : h.Kernel p)
open FormData.IsDirichlet.Kernel
variable (e : A.IsClosure h) (q : SmoothKernel I p) {b N R : ℝ} [I.Boundaryless]

/-- The pointwise Li–Yau inequality for a positive heat kernel and its symbol. -/
def PointwiseLY (A : DiffusionSymbol I X) (p : ℝ → X → X → ℝ) (M Λ δ : ℝ) : Prop :=
  ∀ t > 0, ∀ x y, A.pair (log ∘ p t x) (log ∘ p t x) y ≤
    δ * deriv (fun s => log (p s x y)) t + Λ + M/t

include K e
omit [I.Boundaryless] in
theorem pointwise_iff (w : SmoothRows I p) {M Λ δ : ℝ} :
    A.PointwiseLY p M Λ δ ↔ h.HasLY e.dominant p M Λ δ := by
  have c (t : ℝ) (ht : 0 < t) (x : X) : CMDiff ∞ (log ∘ p t x) := fun y =>
    (Real.contDiffAt_log.mpr (K.pos _ ht x y).ne').contMDiffAt.comp y (w x _ ht y).space
  constructor
  · intro l t ht x
    filter_upwards [e.gamma_smooth (c t ht x)] with y hy
    have a := l t ht x y
    rw [((w x _ ht y).time.log (K.pos _ ht x y).ne').deriv] at a
    exact hy.trans_le a
  intro l t ht x y
  have d : Continuous (fun z => deriv (fun s => p s x z) t) :=
    (show CMDiff ∞ (dt (fun s => p s x) t) from fun z => (w x _ ht z).dt.space).continuous
  have u : Continuous (p t x) := (show CMDiff ∞ (p t x) from fun z => (w x _ ht z).space).continuous
  have z : ∀ᵐ a ∂μ, A.pair (log ∘ p t x) (log ∘ p t x) a ≤
      δ * (deriv (fun s => p s x a) t / p t x a) + Λ + M/t := by
    filter_upwards [l t ht x,e.gamma_smooth (c t ht x)] with a ha hb
    exact hb.symm.trans_le ha
  rw [((w x _ ht y).time.log (K.pos _ ht x y).ne').deriv]
  exact closure_minimal Subset.rfl (isClosed_le (A.pair_continuous (c t ht x) (c t ht x))
    (((continuous_const.mul (d.div u (fun a => (K.pos _ ht x a).ne'))).add continuous_const).add
      continuous_const)) (Measure.dense_of_ae z y)

end DiffusionSymbol
end
end LiYau
