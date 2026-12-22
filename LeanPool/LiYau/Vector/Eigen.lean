/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketKernel
public import LeanPool.LiYau.Form.HeatEigen

/-! # Smooth eigenfunctions of compact vector-field systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet

/-- The positive spectral parameters admitting nonzero smooth eigenfunctions of the corrected
operator. -/
def smoothSpectrum (V : ι → Field I X) (A : ι → X → ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ f : X → ℝ, CMDiff ∞ f ∧ f ≠ 0 ∧ ∀ x, laplace V A f x = -r * f x}

variable (B : ∀ i, Adjoint μ (V i) (A i))
include B

theorem smooth_eigen {v : Lp ℝ 2 μ} (c : CMDiff ∞ f) (j : ⇑v =ᵐ[μ] f) :
    (form μ V).HasOperator v (r • v) ↔ ∀ x, laplace V A f x = -r * f x := by
  obtain ⟨a,w,e,k,m⟩ := generator V A B c (HasCompactSupport.of_compactSpace _)
  rw [show (form μ V).j a = v from Lp.ext (e.trans j.symm)] at m
  have b : ⇑(-w) =ᵐ[μ] fun x => -laplace V A f x := by
    filter_upwards [Lp.coeFn_neg w,k] with x u h
    rw [u,Pi.neg_apply,h]
  have z : ⇑(r • v) =ᵐ[μ] fun x => r*f x := by
    filter_upwards [Lp.coeFn_smul r v,j] with x u h
    rw [u,Pi.smul_apply,smul_eq_mul,h]
  constructor
  · intro l
    rw [(dirichlet μ V (adjointsOf B)).operator_unique m l] at b
    have q := Measure.eq_of_ae_eq (b.symm.trans z)
      (laplace_continuous B c).neg (continuous_const.mul c.continuous)
    intro x
    rw [neg_mul]
    exact neg_eq_iff_eq_neg.mp (congrFun q x)
  intro l
  have q : -w = r • v := by
    apply Lp.ext
    filter_upwards [b,z] with x hx hy
    rw [hx,hy,l,neg_mul,neg_neg]
  rwa [← q]


theorem WeakRegular.eigen (q : WeakRegular μ V) {v : Lp ℝ 2 μ}
    (l : (form μ V).HasOperator v (r • v)) :
    ∃ f : X → ℝ, CMDiff ∞ f ∧ ⇑v =ᵐ[μ] f ∧ ∀ x, laplace V A f x = -r * f x := by
  obtain ⟨g,c,j⟩ := q.heat B one_pos v
  have t := (Kernel.heat_eigen_iff (dirichlet μ V (adjointsOf B))).mp l 1 one_pos
  rw [t] at j
  have d : CMDiff ∞ (fun x => (exp (-r*1))⁻¹ * g x) := contMDiff_const.mul c
  have e : ⇑v =ᵐ[μ] fun x => (exp (-r*1))⁻¹ * g x := by
    filter_upwards [j,Lp.coeFn_smul (exp (-r*1)) v] with x a b
    rw [← a,b,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  exact ⟨_,d,e,(smooth_eigen B d e).mp l⟩

theorem WeakRegular.spectrum (q : WeakRegular μ V) :
    (form μ V).positiveSpectrum = smoothSpectrum V A := by
  ext r
  constructor
  · rintro ⟨hr,v,n,l⟩
    obtain ⟨f,c,j,e⟩ := q.eigen B l
    refine ⟨hr,f,c,?_,e⟩
    intro i
    rw [i] at j
    exact n (Lp.ext (j.trans (Lp.coeFn_zero _ _ _).symm))
  rintro ⟨hr,f,c,n,l⟩
  have m := c.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hr,m.toLp f,?_,(smooth_eigen B c m.coeFn_toLp).mpr l⟩
  intro e
  have j := m.coeFn_toLp
  rw [e] at j
  exact n (Measure.eq_of_ae_eq (j.symm.trans (Lp.coeFn_zero _ _ _)) c.continuous continuous_zero)

end
end LiYau.VectorForm
