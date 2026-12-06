/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Configuration
public import LeanPool.C182DirectionalRank.Fredholm.SpectralSectionAlgebra

/-! All spatial multiplicative test functions on one configuration law. Positive fields are
not required to be constant on a detector. The input amplitudes multiply the original
mode functions before their Gram determinant is taken; cross terms are preserved. -/

@[expose] public section
noncomputable section
open MeasureTheory Finset C182Fredholm C182Law Filter
open scoped ComplexConjugate Topology ENNReal
namespace C182Joint
variable {X I : Type*} [MeasurableSpace X]
/-- Weight on a configuration given by the product of the squared point marks. -/
def mark (a : X → ℝ) (p : Config X) : ℝ≥0∞ := ENNReal.ofReal (∏ i, a (p.2 i)^2)
theorem mark_measurable {a : X → ℝ} (ha : Measurable a) : Measurable (mark a) := by
  apply config_measurable;intro n
  change Measurable (fun p : Fin n → X => ENNReal.ofReal (∏ i, (a (p i))^2))
  exact (Finset.measurable_fun_prod _ fun i _ => (ha.comp (measurable_pi_apply i)).pow_const
      2).ennreal_ofReal

/-- Mode functions multiplied pointwise by the real mark. -/
def marked (a : X → ℝ) (f : I → X → ℂ) (i : I) (y : X) : ℂ := (a y:ℂ)*f i y
omit [MeasurableSpace X] in
theorem marked_corr {J : Type*} [Fintype J] (a : X → ℝ) (f : J → X → ℂ) {n} (p : Fin n → X) :
    corr (kernel (marked a f)) p = (↑(∏ i, a (p i)^2:ℝ):ℂ) * corr (kernel f) p := by
  classical
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => kernel f (p i) (p j)
  let v (i : Fin n) : ℂ := a (p i)
  have ke (i j : Fin n) : kernel (marked a f) (p i) (p j) = v i * (v j * E i j) := by
    simp only [kernel,marked,map_mul,Complex.conj_ofReal,E,Matrix.of_apply,v,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro _ _;ring
  change (Matrix.of fun i j => kernel (marked a f) (p i) (p j)).det = _ * E.det
  simp_rw [ke]
  have dc := Matrix.det_mul_column v (Matrix.of fun i j => v j * E i j)
  simp only [Matrix.of_apply] at dc
  rw [dc,Matrix.det_mul_row v E]
  rw [←mul_assoc,←Finset.prod_mul_distrib,Complex.ofReal_prod]
  congr 2; ext i; simp [v,pow_two]

theorem sector_mark [DecidableEq I] (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ)
    (s : Finset I) (a : X → ℝ) (ha : Measurable a)
    (hm : ∀ i j, Integrable (fun y => marked a f i y * conj (marked a f j y)) μ) :
    (∫⁻ p, mark a ⟨s.card,p⟩ ∂sector μ f s) =
        ENNReal.ofReal (gramMatrix μ (fun j : s => marked a f j.val)).det.re := by
  let F (p : Fin s.card → X) := (corr (kernel fun j : s => f j.val) p).re / (s.card.factorial:ℝ)
  let M := Measure.pi (fun _ : Fin s.card => μ)
  have fi : Integrable F M := ((integrated_ordered_gram μ (fun j : s => f j.val) (fun i j => hi _
      _) s.card).1.re).div_const _
  have meas : Measurable (fun p : Fin s.card → X => mark a ⟨s.card,
      p⟩) := (mark_measurable ha).comp (tuple_measurable (X:=X) s.card)
  change (∫⁻ p, mark a ⟨s.card,p⟩ ∂M.withDensity fun p => ENNReal.ofReal (F p)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ fi.aemeasurable.ennreal_ofReal meas.aemeasurable]
  rw [←sector_mass μ (marked a f) s hm,sector,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  apply lintegral_congr;intro p
  change ENNReal.ofReal (F p) * ENNReal.ofReal (∏ i, (a (p i))^2) = _
  rw [←ENNReal.ofReal_mul (div_nonneg (density_nonneg f s p) (Nat.cast_nonneg _))]
  congr 1
  have eq := marked_corr a (fun j : s => f j.val) p
  change (corr (kernel fun j : s => f j.val) p).re / _ * _ =
    (corr (kernel (marked a (fun j : s => f j.val))) p).re / _
  rw [eq]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];ring

theorem spatial_transform [DecidableEq I] (μ : Measure X) [SigmaFinite μ]
    (f : I → X → ℂ) (q : I → ℝ) (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ)
    (a : X → ℝ) (ha : Measurable a)
    (hm : ∀ i j, Integrable (fun y => marked a f i y * conj (marked a f j y)) μ) :
    (∫⁻ p, mark a p ∂configLaw μ f q) = ENNReal.ofReal (Z q)⁻¹ *
      ∑' s : Finset I, ENNReal.ofReal (gramMatrix μ (fun j : s => marked a f j.val)).det.re := by
  rw [configLaw, lintegral_sum_measure, ←ENNReal.tsum_mul_left]
  congr 1;funext s
  rw [lintegral_smul_measure,lintegral_map (mark_measurable ha) (tuple_measurable _)]
  exact congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (Z q)⁻¹ * v) (sector_mark μ f hi s a ha hm)

theorem finite_minor_sum [DecidableEq I] (μ : Measure X) (f : I → X → ℂ) (F : Finset I) :
    (1+gramMatrix μ (fun j : F => f j.val)).det.re =
    ∑ s ∈ F.powerset, (gramMatrix μ (fun j : s => f j.val)).det.re := by
  classical
  rw [det_one_add_principal,Complex.re_sum,←sum_subsets_subtype]
  apply Finset.sum_congr rfl;intro t _
  let emb : F ↪ I := Function.Embedding.subtype _
  exact congrArg Complex.re (Matrix.det_submatrix_equiv_self (t.equivMap emb)
    (gramMatrix μ (fun j : t.map emb => f j.val)))

end C182Joint
