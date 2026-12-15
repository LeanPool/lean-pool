/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Law.CountMeasure
public import LeanPool.C182DirectionalRank.C182Full.ScalarMoment

/-! Countably many active point-feature coordinates suffice for an actual
countable spectral construction, even when an ONB index itself is not countable.
Convergence of each integrated continuum determinant is proved before reading it
as a binomial moment. -/

@[expose] public section
noncomputable section
open C182Fredholm C182Rank C182Full Finset Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182Law
variable {X H I : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem active_coefficients (μ : Measure X) [IsFiniteMeasure μ] (e : X → H)
    (b : HilbertBasis I ℂ H) (ce : Continuous e) {B : ℝ} (bound : ∀ y, ‖e y‖ ^ 2 ≤ B)
    (x : I → ℝ) [DecidableEq I] (entries : ∀ i j, (∫ p,
        frameCoefficient b e i p * conj (frameCoefficient b e j p) ∂μ)
        = if i = j then (x i : ℂ) else 0) :
    ∃ (U : Set I) (_hU : U.Countable), (∀ i, i ∉ U → frameCoefficient b e i = 0) ∧
      ∀ k, Tendsto (fun s : Finset U => ((factorialPoly (fun j : U => x j.val) s).coeff k).re)
        atTop (𝓝 (coefficient μ (featureKernel e) k)) := by
  classical
  let φ := frameCoefficient b e
  have cc (i : I) : Continuous (φ i) := continuous_const.inner ce
  obtain ⟨U,hu,hz⟩ := countable_active_coordinates b e cc
  let _ := hu.to_subtype
  let f (j : U) := φ j.val
  have sq1 (i : I) (y : X) : ‖φ i y‖^2 ≤ B := by
    have h := (frameCoefficient_bessel b e {i} y).trans (bound y)
    simpa only [Finset.sum_singleton] using h
  have hi (i j : U) : Integrable (fun y => f i y * conj (f j y)) μ := by
    apply Integrable.of_bound ((cc _).mul (Complex.continuous_conj.comp (cc
        _))).aestronglyMeasurable B
    apply Eventually.of_forall;intro y
    change ‖φ i.val y * conj (φ j.val y)‖ ≤ B
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq1 i y,sq1 j y,sq_nonneg (‖φ i y‖-‖φ j y‖)]
  have hb (s : Finset U) (y : X) : (∑ i : s, ‖f i.val y‖^2) ≤ B := by
    rw [Finset.sum_coe_sort s (fun j => ‖f j y‖^2)]
    simpa only [Finset.sum_map,Function.Embedding.coe_subtype,f,φ] using
      (frameCoefficient_bessel b e (s.map (Function.Embedding.subtype (· ∈ U))) y).trans (bound y)
  have mat (s : Finset U) : sectionGram μ f s = Matrix.diagonal (fun j : s => (x j.val.val:ℂ)) := by
    ext i j
    change (∫ p, frameCoefficient b e i.val.val p * conj (frameCoefficient b e j.val.val p) ∂μ) = _
    rw [entries];simp only [Matrix.diagonal_apply,Subtype.ext_iff]
  have ek (a c : X) : Tendsto (fun s : Finset U => sectionKernel f s a c) atTop (𝓝 (inner ℂ (e a)
      (e c))) := by
    let g (i : I) := conj (φ i a) * φ i c
    have allg : HasSum g (inner ℂ (e a) (e c)) := by
      simpa only [g,φ,frameCoefficient,inner_conj_symm] using b.hasSum_inner_mul_inner (e a) (e c)
    have sub : Function.support g ⊆ U := by
      intro i h
      by_contra h'
      exact h (by simp [g,φ,hz i h'])
    have gg := (hasSum_subtype_iff_of_support_subset sub).mpr allg
    simp_rw [sectionKernel_eq_sum]; exact gg
  refine ⟨U,hu,hz,fun k => ?_⟩
  have lim (p : Fin k → X) : Tendsto (fun s : Finset U => corr (sectionKernel f s) p) atTop (𝓝
      (corr (featureKernel e) p)) := by
    have hh : Tendsto (fun s : Finset U => Matrix.of fun i j => sectionKernel f s (p i) (p j))
        atTop (𝓝 (Matrix.of fun i j => featureKernel e (p i) (p j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ek _ _
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hh
  have hc : Tendsto (fun s : Finset U => coefficient μ (sectionKernel f s) k)
      atTop (𝓝 (coefficient μ (featureKernel e) k)) := by
    apply Filter.Tendsto.div_const
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B^k)
    · exact Eventually.of_forall fun s => ((integrated_ordered_gram μ (fun j : s => f j.val)
          (fun i j => hi _ _) k).1).re.aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun p =>
        (Complex.abs_re_le_norm _).trans (corr_finite_bounds _ B (hb s) p).2
    · exact integrable_const _
    · exact Eventually.of_forall fun p => Complex.continuous_re.continuousAt.tendsto.comp (lim p)
  have he (s : Finset U) : coefficient μ (sectionKernel f s) k = ((factorialPoly (fun j : U => x
      j.val) s).coeff k).re := by
    have h := finite_gram_coefficient μ (fun j : s => f j.val) (fun i j => hi _ _) k
    change _ = ((detPolynomial (sectionGram μ f s)).coeff k).re at h
    rw [mat,detPoly_diagonal (fun j : U => x j.val)] at h; exact h
  simpa only [he] using hc
end C182Law
