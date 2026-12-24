/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Dirichlet
public import LeanPool.LiYau.Symbol.Intrinsic

/-! # Intrinsic identification directly from the symbol and the density -/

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
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

theorem isClosure (A : DiffusionSymbol I X) : A.IsClosure (A.dirichlet s) := by
  constructor
  · intro g c k
    let u : A.Test μ := (⟨g,c,k⟩ : ↥(A.tests μ))
    exact ⟨u,u.ae⟩
  · intro f g a b c k d l e i
    let u : A.Test μ := (⟨f,c,k⟩ : ↥(A.tests μ))
    let v : A.Test μ := (⟨g,d,l⟩ : ↥(A.tests μ))
    have y : a = (u : A.Space μ) := injective s A (Lp.ext (e.trans u.ae.symm))
    have z : b = (v : A.Space μ) := injective s A (Lp.ext (i.trans v.ae.symm))
    rw [y,z]
    exact u.energy_eq v
  · intro a
    obtain ⟨u,t⟩ := seq a
    let w : ℕ → (A.form μ).coreSpace := fun n =>
      ⟨⟨⟨(u n).val,(u n).smooth.continuous⟩,(u n).compact⟩,u n,(u n).ae⟩
    refine ⟨w,fun n => (u n).smooth,t.congr fun n => ?_⟩
    exact (A.dirichlet s).rep_unique (u n).ae ((A.dirichlet s).coreLift_ae (w n))

omit [IsLocallyFiniteMeasure μ] in
/-- Proposition prop:intrinsic-id, for a smooth positive density and the polar
distance of a smooth nonnegative symbol on a boundaryless manifold. -/
theorem intrinsic [I.Boundaryless] (d : A.SubunitDistance) :
    letI := s.locallyFinite
    ∃ b : (A.dirichlet s).EnergyDominant, (A.dirichlet s).Intrinsic b ∧
      (∀ f : X → ℝ, (A.dirichlet s).Admissible b f ↔ LipschitzWith 1 f) ∧
      ∀ f : X → ℝ, CMDiff ∞ f →
        (A.dirichlet s).localGamma b f =ᵐ[μ] A.pair f f := by
  have := s.locallyFinite
  have := s.full
  have p := A.isClosure s
  exact ⟨p.dominant,p.intrinsic s d,fun _ => p.admissible_iff s d,fun _ c => p.gamma_smooth c⟩

end DiffusionSymbol
end
end LiYau
