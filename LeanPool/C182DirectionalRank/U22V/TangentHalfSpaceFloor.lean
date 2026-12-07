/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.VisibleGramFloor
public import Mathlib.Analysis.Fourier.LpSpace

/-! Use normal coordinates (t,y) and the full tangent half-space t > a. A scalar
field is represented in the iterated Hilbert space L²(t > a; L²(y)).
Partial Fourier transformation is the actual unitary Mathlib transform in y.
The finite internal spin coordinates remain in the original tag basis. -/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory FourierTransform
namespace U22V

variable {ι κ X H : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem slice_energy {μ : Measure X} (f : Lp H 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem sum_slice_energy {μ : Measure X} (f : ι → Lp H 2 μ) :
    ∫ x, ∑ i, ‖f i x‖ ^ 2 ∂μ = ∑ i, ‖f i‖ ^ 2 := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ slice_energy (f i)
  · intro i _
    exact memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i)) |>.mp (Lp.memLp (f i))

omit [InnerProductSpace ℂ H] in
private theorem slice_sum_integrable {μ : Measure X} (f : ι → Lp H 2 μ) :
    Integrable (fun x ↦ ∑ i, ‖f i x‖ ^ 2) μ :=
  integrable_finsetSum _ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i))

private theorem integrate_slice_comparison {μ : Measure X} (m : ℝ)
    (f : ι → Lp H 2 μ) (g : κ → Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, m * ∑ i, ‖f i x‖ ^ 2 ≤ ∑ j, ‖g j x‖ ^ 2) :
    m * (∑ i, ‖f i‖ ^ 2) ≤ ∑ j, ‖g j‖ ^ 2 := by
  rw [← sum_slice_energy f, ← sum_slice_energy g, ← integral_const_mul]
  exact integral_mono_ae ((slice_sum_integrable f).const_mul _) (slice_sum_integrable g) h

private theorem synthesis_ae {μ : Measure X} (w : ι → ℂ) (f : ι → Lp H 2 μ) :
    ∀ᵐ x ∂μ, (∑ i, w i • f i : Lp H 2 μ) x = ∑ i, w i • f i x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun i ↦ w i • f i)
  have hsmul : ∀ i, ∀ᵐ x ∂μ, (w i • f i : Lp H 2 μ) x = w i • f i x :=
    fun i ↦ Lp.coeFn_smul (w i) (f i)
  filter_upwards [hsum, ae_all_iff.mpr hsmul] with x hx hy
  simpa only [Finset.sum_apply, hy] using hx

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]

/-- Physical-space tangent-half-space energy in adapted Cartesian coordinates, with
finite complex tags. The same constant works at every offset, for all fields, and
across all admitted visibility patterns. The support condition is imposed on
the actual partial Fourier coefficients. -/
theorem tangent_halfSpace_partial_fourier_floor (u : ι → EuclideanSpace ℂ κ)
    (families : Finset (Finset ι))
    (hi : ∀ s ∈ families, LinearIndependent ℂ (fun i : s ↦ u i)) :
    ∃ m : ℝ, 0 < m ∧ ∀ (a : ℝ) (visible : Z → Finset ι)
      (f : ι → Lp (Lp (α := Z) ℂ 2) 2 (volume.restrict (Set.Ioi a))),
      (∀ᵐ t ∂volume.restrict (Set.Ioi a), ∀ᵐ z ∂(volume : Measure Z),
        visible z ∈ families ∧ ∀ i ∉ visible z, (𝓕 ((f i) t) : Lp (α := Z) ℂ 2) z = 0) →
      m * (∑ i, ‖f i‖ ^ 2) ≤ ∑ j, ‖∑ i, u i j • f i‖ ^ 2 := by
  classical
  obtain ⟨m, hm, hfloor⟩ := uniform_visible_complex_tag_floor u families hi
  refine ⟨m, hm, ?_⟩
  intro a visible f hs
  let μ := volume.restrict (Set.Ioi a)
  let g := fun j ↦ ∑ i, u i j • f i
  change m * _ ≤ ∑ j, ‖g j‖ ^ 2
  apply integrate_slice_comparison m f g
  have houter : ∀ j, ∀ᵐ t ∂μ, (g j) t = ∑ i, u i j • (f i) t :=
    fun j ↦ synthesis_ae (fun i ↦ u i j) f
  filter_upwards [hs, ae_all_iff.mpr houter] with t hst hgt
  let F : ι → Lp (α := Z) ℂ 2 := fun i ↦ 𝓕 ((f i) t)
  let G : κ → Lp (α := Z) ℂ 2 := fun j ↦ 𝓕 ((g j) t)
  have hG (j : κ) : G j = ∑ i, u i j • F i := by
    simp [G, F, hgt j, fourier_sum]
  have hinner (j : κ) : ∀ᵐ z ∂(volume : Measure Z), (G j) z = ∑ i, u i j • (F i) z := by
    rw [hG]
    exact synthesis_ae (fun i ↦ u i j) F
  have hf := integrate_slice_comparison m F G (by
    filter_upwards [hst, ae_all_iff.mpr hinner] with z hz hgz
    have h := hfloor (visible z) hz.1 (fun i ↦ F i z) hz.2
    rw [EuclideanSpace.norm_sq_eq] at h
    have heval (j : κ) : (∑ i, F i z • u i) j = (G j) z := by
      rw [hgz]
      let ev := PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : κ ↦ ℂ) j
      change ev (∑ i, F i z • u i) = _
      simp [map_sum, ev, smul_eq_mul, mul_comm]
    simpa only [heval] using h)
  simpa [F, G] using hf

end U22V
