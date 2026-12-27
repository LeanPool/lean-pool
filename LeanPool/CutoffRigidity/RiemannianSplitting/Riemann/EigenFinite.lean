/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool.

module

public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.EigenSubspace
public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedFinal
import LeanPool.CutoffRigidity.RiemannianSplitting.RiemannianParallelPairing
public import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSupport

/-! # The first eigenspace is finite dimensional; orthonormal eigenbasis; `k₁ > 0` iff an
eigenfunction exists

Under the hypotheses of `riemannian_gaussian_splitting`:

* `eigenSub`: smooth `L²` eigenfunctions of `-𝓛` with eigenvalue `ρ` form a vector space;
* `eigenfunction_eq_zero_of_grad_zero`: an eigenfunction whose gradient vanishes at one point is `0`
  (parallel gradient + connectedness);
* `finiteDimensional_eigenClasses`: the span of the `L²` classes is finite dimensional,
  so `mFirstEigenDim` is the true dimension;
* `exists_orthonormal_eigenbasis_with_representatives`: an orthonormal basis with
  smooth eigenfunction representatives;
* `mFirstEigenDim_pos_iff`: `0 < k₁` iff there is a nonzero eigenfunction.

The final equivalence characterizes nontriviality of the smooth eigenspace.
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CutCur

section EigenFinite

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M]

variable [IsRiemannianManifold 𝓘(ℝ, F) M] [ConnectedSpace M] [CompleteSpace M] [BorelSpace M]

omit [MeasurableSpace F]
  [BorelSpace F]
  [IsRiemannianManifold 𝓘(ℝ, F) M]
  [CompleteSpace M]
  [BorelSpace M] in
/-- An eigenfunction (eigenvalue `ρ ≠ 0`) with parallel gradient and vanishing gradient at one
point is identically zero. -/
theorem eigenfunction_eq_zero_of_grad_zero {V : M → ℝ} {μ : Measure M} {ρ : ℝ} (hρ : ρ ≠ 0)
    {h : M → ℝ} (hh : IsMEigenfunction F μ V ρ h)
    (hpar : ∀ x, CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) M (mgrad F h) x = 0)
    (x₀ : M) (h0 : mgrad F h x₀ = 0) : h = 0 := by
  have hgrad : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (T% (mgrad F h)) :=
    (WReg.contMDiff_mgrad hh.1).of_le (by simp)
  have hg : ∀ x, mgrad F h x = 0 := by
    intro x
    have hpair := CutoffRigidity.inner_parallel_eq_of_preconnected hgrad hgrad hpar hpar x x₀
    rw [h0, inner_zero_left, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hpair
    exact hpair
  funext x
  have e := hh.2.2 x
  have : mgenerator F V h x = 0 := by
    unfold mgenerator mlaplacian
    rw [hpar x, hg x]; simp
  rw [this] at e
  have : ρ * h x = 0 := by linarith
  simpa [hρ] using this

variable {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsProbabilityMeasure μ]
  (hμ : IsWeightedVolume F μ V) {ρ : ℝ} (hρ : 0 < ρ) (hCD : CD F ρ V)
  (hgap : mSpectralGap F μ = ρ)

include hV hμ hρ hCD hgap in
/-- The space of smooth `L²` eigenfunctions with eigenvalue `ρ` is finite dimensional
(its dimension is at most `dim F`). -/
theorem finiteDimensional_eigenSub [Nonempty M] :
    FiniteDimensional ℝ (eigenSub F μ V ρ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hE : ∀ f : eigenSub F μ V ρ, IsMEigenfunction F μ V ρ f.val := fun f => f.property
  let Φ : eigenSub F μ V ρ →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) x₀ :=
    { toFun := fun f => mgrad F f.val x₀
      map_add' := fun f g => by
        have := mgrad_add' F (hE f).1 (hE g).1 x₀
        exact this
      map_smul' := fun c f => mgrad_const_mul F (f := f.val) c x₀ }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact eigenfunction_eq_zero_of_grad_zero F hρ.ne' f.property
      (fun x => manifold_eigenfunction_parallel_gradient F hV hμ hρ hCD hgap f.property x) x₀ hf
  exact Module.Finite.of_injective Φ hinj

include hV hμ hρ hCD hgap in
theorem finiteDimensional_eigenClasses [Nonempty M] :
    FiniteDimensional ℝ (eigenClasses F μ V ρ) := by
  have := finiteDimensional_eigenSub F hV hμ hρ hCD hgap
  rw [eigenClasses, Submodule.copy_eq]
  infer_instance

include hgap in
omit [MeasurableSpace F]
  [BorelSpace F]
  [IsRiemannianManifold 𝓘(ℝ, F) M]
  [ConnectedSpace M]
  [CompleteSpace M]
  [BorelSpace M]
  [IsProbabilityMeasure μ] in
/-- `mFirstEigenDim` is the genuine dimension of the eigenspace of classes (which is finite
dimensional). -/
theorem mFirstEigenDim_eq_finrank :
    mFirstEigenDim F μ V = Module.finrank ℝ (eigenClasses F μ V ρ) := by
  unfold mFirstEigenDim
  rw [hgap]
  rw [show Submodule.span ℝ {u : M →₂[μ] ℝ | ∃ f, IsMEigenfunction F μ V ρ f ∧ f =ᵐ[μ] u} =
    eigenClasses F μ V ρ from Submodule.span_eq (eigenClasses F μ V ρ)]


include hV hμ hρ hCD hgap in
/-- An orthonormal basis of the `L²` eigenspace, with smooth representatives. -/
theorem exists_orthonormal_eigenbasis_with_representatives :
    ∃ b : OrthonormalBasis (Fin (mFirstEigenDim F μ V)) ℝ (eigenClasses F μ V ρ),
      ∃ T : Fin (mFirstEigenDim F μ V) → M → ℝ,
        (∀ i, IsMEigenfunction F μ V ρ (T i)) ∧
        (∀ i, T i =ᵐ[μ] (b i : M →₂[μ] ℝ)) ∧
        ∀ i j, ∫ y, T i y * T j y ∂μ = if i = j then 1 else 0 := by
  have hfin := finiteDimensional_eigenClasses F hV hμ hρ hCD hgap
  have hk := mFirstEigenDim_eq_finrank F (V := V) hgap
  let b : OrthonormalBasis (Fin (mFirstEigenDim F μ V)) ℝ (eigenClasses F μ V ρ) :=
    (stdOrthonormalBasis ℝ (eigenClasses F μ V ρ)).reindex (finCongr hk.symm)
  have hmem : ∀ i, ∃ f, IsMEigenfunction F μ V ρ f ∧ f =ᵐ[μ] ((b i : eigenClasses F μ V ρ) :
      M →₂[μ] ℝ) := fun i => (b i).property
  choose T hT hTb using hmem
  refine ⟨b, T, hT, hTb, fun i j => ?_⟩
  have h1 : ∫ y, T i y * T j y ∂μ = inner ℝ (b i : M →₂[μ] ℝ) (b j : M →₂[μ] ℝ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hTb i, hTb j] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [h1]
  have := orthonormal_iff_ite.mp b.orthonormal i j
  rw [Submodule.coe_inner] at this
  exact this

include hV hμ hρ hCD hgap in
/-- An integral-orthonormal family of smooth eigenfunctions indexed by the eigenspace dimension. -/
theorem exists_orthonormal_eigenbasis :
    ∃ T : Fin (mFirstEigenDim F μ V) → M → ℝ, (∀ i, IsMEigenfunction F μ V ρ (T i)) ∧
      ∀ i j, ∫ y, T i y * T j y ∂μ = if i = j then 1 else 0 := by
  obtain ⟨_, T, hT, _, hTo⟩ :=
    exists_orthonormal_eigenbasis_with_representatives F hV hμ hρ hCD hgap
  exact ⟨T, hT, hTo⟩

include hV hμ hρ hCD hgap in
/-- The first eigenspace has positive dimension exactly when it contains a nonzero smooth
`L²` eigenfunction. -/
theorem mFirstEigenDim_pos_iff :
    0 < mFirstEigenDim F μ V ↔
      ∃ f, IsMEigenfunction F μ V ρ f ∧ ∃ x, f x ≠ 0 := by
  have hfin := finiteDimensional_eigenClasses F hV hμ hρ hCD hgap
  rw [mFirstEigenDim_eq_finrank F (V := V) hgap, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨⟨u, f, hf, hfu⟩, hne⟩
    refine ⟨f, hf, ?_⟩
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    apply Lp.ext
    have : f = 0 := funext hall
    filter_upwards [hfu] with x hx
    rw [← hx, this]; simp
  · rintro ⟨f, hf, x, hx⟩
    have hcont : Continuous f := hf.1.continuous
    have hopen : IsOpen {y | f y ≠ 0} := isOpen_ne_fun hcont continuous_const
    have := isOpenPosMeasure_of_weighted F hV hμ
    have hpos := hopen.measure_pos μ ⟨x, hx⟩
    refine ⟨⟨hf.2.1.toLp f, f, hf, (MemLp.coeFn_toLp hf.2.1).symm⟩, ?_⟩
    intro h0
    have h1 : hf.2.1.toLp f = 0 := congrArg Subtype.val h0
    have h2 : f =ᵐ[μ] 0 := by
      have := (MemLp.coeFn_toLp hf.2.1).symm.trans
        ((Lp.ext_iff.mp h1 |> fun h => h))
      exact this.trans (Lp.coeFn_zero _ _ _)
    have h3 : μ {y | f y ≠ 0} = 0 := by
      have := ae_iff.mp h2
      simpa using this
    exact hpos.ne' h3

end EigenFinite

end CutCur
