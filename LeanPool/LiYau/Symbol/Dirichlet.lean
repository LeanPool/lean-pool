/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Locality
public import LeanPool.LiYau.Symbol.Markov

/-! # The regular strongly local Dirichlet form associated to a smooth symbol -/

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

omit s [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem dense (A : DiffusionSymbol I X) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    DenseRange (A.form μ).j := by
  change Dense (↑(LinearMap.range (A.form μ).j.toLinearMap) : Set (Lp ℝ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_orthogonal] at hu
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro g d l
  let b : A.Test μ := (⟨g,d,l⟩ : ↥(A.tests μ))
  have q : ⇑((A.form μ).j b) =ᵐ[μ] g := b.ae
  simp only [smul_eq_mul]
  rw [← pairing q,real_inner_comm]
  exact hu ((A.form μ).j b) ⟨b,rfl⟩


theorem dirichlet (A : DiffusionSymbol I X) : (A.form μ).IsDirichlet := by
  refine ⟨injective s A,dense A μ,?_,energy_nonneg,graph_norm,markov,?_,?_,
    fun _ o _ t _ r e => stronglyLocal s o t r e⟩
  · intro a b
    rw [energy,energy,real_inner_comm a,real_inner_comm ((A.form μ).j a)]
  · intro a
    obtain ⟨w,t⟩ := seq a
    apply mem_closure_of_tendsto t
    filter_upwards with n
    exact ⟨_,(w n).smooth.continuous,(w n).compact,(w n).ae⟩
  · intro f c k ε p
    obtain ⟨g,t,z⟩ := c.exists_contMDiff_approx I ⊤ (ε:=fun _ => ε) continuous_const (fun _ => p)
    have l : HasCompactSupport (g : X → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact k.isCompact (z.trans subset_closure)
    let a : A.Test μ := (⟨g,g.contMDiff,l⟩ : ↥(A.tests μ))
    exact ⟨a,g,g.contMDiff.continuous,l,a.ae,fun x => by simpa [Real.dist_eq] using t x⟩

end DiffusionSymbol
end
end LiYau
