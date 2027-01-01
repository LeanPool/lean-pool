/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Upper
public import LeanPool.LiYau.Symbol.GradientPath
public import LeanPool.LiYau.Symbol.Touch
public import LeanPool.LiYau.Symbol.ContactEnergy

/-! # Intrinsic metric of a smooth diffusion symbol, including variable rank -/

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

namespace IsClosure
variable (p : A.IsClosure h)
include p
variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
variable [I.Boundaryless]

theorem admissible_iff (d : A.SubunitDistance) :
    h.Admissible p.dominant f ↔ LipschitzWith 1 f :=
  ⟨fun a => d.upper a.1 (fun _ _ c m => p.touch s a c m),
    fun l => p.contact_admissible l.continuous (d.contact l)⟩

/-- The polar distance, assumed finite and inducing the given manifold topology,
is the intrinsic metric for the closure of the symbol form. -/
theorem intrinsic (d : A.SubunitDistance) : h.Intrinsic p.dominant := by
  intro x y
  constructor
  · rintro _ ⟨f,a,rfl⟩
    have q := ((p.admissible_iff s d).mp a).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at q
    exact (le_abs_self _).trans q
  intro r l
  have b : LipschitzWith 1 (fun z => dist z y) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [NNReal.coe_one,one_mul,Real.dist_eq]
      exact abs_dist_sub_le _ _ _
  exact l ⟨_,(p.admissible_iff s d).mpr b,by simp⟩

end IsClosure
end DiffusionSymbol
end
end LiYau
