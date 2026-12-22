/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Closure

/-! # Local energy density for smooth functions -/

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
variable [SigmaFinite μ]
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

theorem gamma_compact (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    h.localGamma p.dominant f =ᵐ[μ] A.pair f f := by
  obtain ⟨a,r⟩ := p.mem c k
  let v : D.coreSpace := ⟨⟨⟨f,c.continuous⟩,k⟩,a,r⟩
  have e : h.coreLift v = a := h.rep_unique (h.coreLift_ae v) r
  have g := h.formGamma_core p.dominant v
  rw [e] at g
  apply (h.localGamma_global p.dominant r).trans
  apply g.trans
  unfold gammaCore
  rw [p.measure_eq v c]
  have i := (A.pair_continuous c c).measurable
  filter_upwards [Measure.rnDeriv_withDensity₀ μ i.aemeasurable.ennreal_ofReal] with x hx
  change ((μ.withDensity fun x => ENNReal.ofReal (A.pair f f x)).rnDeriv μ x).toReal = _
  rw [hx,ENNReal.toReal_ofReal (A.pair_nonneg _ _)]

theorem gamma_smooth (c : CMDiff ∞ f) :
    h.localGamma p.dominant f =ᵐ[μ] A.pair f f := by
  have q (n : ℕ) : ∀ᵐ x ∂μ, x ∈ compactCovering X n → h.localGamma p.dominant f x
    = A.pair f f x := by
    obtain ⟨g,U,i,k,o,r,j⟩ := smooth_bump I (isCompact_compactCovering X n)
    have e : EqOn f (g*f) U := by
      intro x hx
      rw [Pi.mul_apply,show g x = 1 from j hx,one_mul]
    have l := h.localGamma_local p.dominant o (f:=f) (g:=g*f) (c:=0)
      (Eventually.of_forall fun x hx => by rw [e hx,add_zero])
    filter_upwards [(ae_restrict_iff' o.measurableSet).mp l,p.gamma_compact (i.mul c) k.mul_right]
      with x hx hy hz
    rw [hx (r hz),hy]
    have a : f =ᶠ[𝓝 x] g*f := Filter.mem_of_superset (o.mem_nhds (r hz)) (fun _ hw => e hw)
    exact A.pair_congr a.symm
  filter_upwards [ae_all_iff.mpr q] with x hx
  obtain ⟨n,hn⟩ :=
    mem_iUnion.mp (show x ∈ ⋃ n, compactCovering X n by rw [iUnion_compactCovering];trivial)
  exact hx n hn


omit [SigmaFinite μ] [CompleteSpace F] [BorelSpace X] [μ.Regular] in
theorem smooth_domain {U : Set X} (c : CMDiff ∞ f) : D.LocalDomain U f := by
  intro x _
  obtain ⟨φ,W,d,k,o,j,l⟩ := smooth_bump I (isCompact_singleton (x:=x))
  obtain ⟨a,e⟩ := p.mem (d.mul c) k.mul_right
  refine ⟨W,o,j (mem_singleton _),a,?_⟩
  filter_upwards [e] with y hy hz
  rw [hy,Pi.mul_apply,show φ y = 1 from l hz,one_mul]

theorem smooth_on {U : Set X} (c : CMDiff ∞ f) (j : ∀ x ∈ U, A.pair f f x ≤ 1)
    (o : IsOpen U) : h.AdmissibleOn p.dominant U f := by
  refine ⟨c.continuous.continuousOn,p.smooth_domain c,?_⟩
  filter_upwards [ae_restrict_of_ae (p.gamma_smooth c),ae_restrict_mem o.measurableSet]
    with x hx hy
  exact hx.trans_le (j x hy)

end IsClosure
end DiffusionSymbol
end
end LiYau
