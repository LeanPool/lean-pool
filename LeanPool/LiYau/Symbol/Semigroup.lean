/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Log

/-! # The classical smooth-data estimate of Baudoin and Garofalo -/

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

/-- The horizontal part of BG17, Theorem 6.1 and (6.1), at lower curvature
bound -R, restricted to short times and nonnegative smooth densities of mass one. -/
def ClassicalBG (A : DiffusionSymbol I X) (μ : Measure X) (p : ℝ → X → X → ℝ)
    (b N R : ℝ) : Prop :=
  ∀ t > 0, R*t < 1 → ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
    (∀ x, 0 ≤ f x) → (∫ y, f y ∂μ) = 1 →
      let u := fun s x => ∫ y, p s x y * f y ∂μ
      ∀ x, A.pair (log ∘ u t) (log ∘ u t) x ≤
        BG.coeff b R t * deriv (fun s => log (u s x)) t + BG.errorTerm b N R t

include e q K

omit [μ.IsOpenPosMeasure] in
theorem semigroup (l : A.ClassicalBG μ p b N R) :
    BG.Semigroup h e.dominant I p b N R := by
  intro t ht r f c k j m
  let u := fun s x => ∫ y, p s x y * f y ∂μ
  have a : CMDiff ∞ (u t) := q.heat_compact ht c.continuous k
  have z : ∀ x, 0 < u t x := average_pos K ht c.continuous k j m
  have i := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
  filter_upwards [e.gamma_smooth a] with x hx
  have w : A.pair (log ∘ u t) (log ∘ u t) x ≤
      BG.coeff b R t * deriv (fun s => log (u s x)) t + BG.errorTerm b N R t :=
    l _ ht r f c k j m x
  have v : DifferentiableAt ℝ (fun s => u s x) t :=
    (K.pair_derivative ht x i.coeFn_toLp).differentiableAt
  rw [A.log_energy a z,(v.hasDerivAt.log (z x).ne').deriv,
    div_le_iff₀ (pow_pos (z x) 2)] at w
  rw [hx]
  refine w.trans_eq ?_
  have p := z x
  change _ = BG.coeff b R t * u t x * deriv (fun s => u s x) t + BG.errorTerm b N R t * u t x ^ 2
  field_simp

end DiffusionSymbol
end
end LiYau
