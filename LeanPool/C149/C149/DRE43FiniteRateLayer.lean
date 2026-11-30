/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43ThresholdIntegral
public import LeanPool.C149.C149.ProfileTrace

/-! # Finite spectral rate layers

Express cutoff masses as finite step functions and integrate each spectral rate.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43ThresholdSupport
open C003B.BlockGap C149.DRE43Completion
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Actual positive-exponent cutoff, with source convention t<gamma. -/
def rateCut (gamma : k → ℝ) (t : ℝ) : Finset k :=
  Finset.univ.filter (fun i => t<gamma i)

/-- Orthonormal columns selected from an arbitrary complex unitary. -/
def cutFrame (E : Matrix.unitaryGroup k ℂ) (S : Finset k) : Matrix k S ℂ :=
  (E : Matrix k k ℂ).submatrix id Subtype.val

lemma cutFrame_isometry (E : Matrix.unitaryGroup k ℂ) (S : Finset k) :
    (cutFrame E S)ᴴ*cutFrame E S=1 := by
  ext i j
  change ((E : Matrix k k ℂ)ᴴ*(E : Matrix k k ℂ)) i.val j.val = (1 : Matrix S S ℂ) i j
  have hEE : (E : Matrix k k ℂ)ᴴ*(E : Matrix k k ℂ)=1 := Unitary.coe_star_mul_self E
  rw [hEE]
  by_cases hij : i=j
  · subst j; simp
  · have hv : i.val≠j.val := fun h => hij (Subtype.ext h)
    simp [hij, hv]

/-- Every cutoff mass is exactly the sum of the selected spectral comparison
weights. This is an equality for arbitrary within-label coherences. -/
lemma cutFrame_mass (E : Matrix.unitaryGroup k ℂ) (C : Matrix k k ℂ) (S : Finset k) :
    mass C (cutFrame E S) =
      ∑ i ∈ S, (((E : Matrix k k ℂ)ᴴ*C*(E : Matrix k k ℂ)) i i).re := by
  rw [mass_eq_compressed_trace]
  have hdiag (i : S) : ((cutFrame E S)ᴴ*C*cutFrame E S) i i =
      ((E : Matrix k k ℂ)ᴴ*C*(E : Matrix k k ℂ)) i.val i.val := by
    simp [cutFrame, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [rTr, Matrix.trace, Matrix.diag, Complex.re_sum, hdiag]
  exact Finset.sum_coe_sort S (fun i => (((E : Matrix k k ℂ)ᴴ*C*(E : Matrix k k ℂ)) i i).re)

omit [DecidableEq k] in
lemma rateCut_measurable (gamma : k → ℝ) : Measurable (rateCut gamma) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [rateCut, Finset.mem_filter, Finset.mem_univ, true_and]
  fun_prop

omit [DecidableEq k] in
/-- Any function of the two finite threshold cut sets is an integrable step
function on bounded intervals. No regularity of an angle decomposition is
assumed, since the two cut sets have a finite joint range. -/
theorem finite_cut_integrable (gamma₀ gamma₁ : k → ℝ)
    (Phi : Finset k × Finset k → ℝ) (u v : ℝ) :
    IntervalIntegrable (fun t => Phi (rateCut gamma₀ t,rateCut gamma₁ t)) volume u v := by
  classical
  have hm := (measurable_of_finite Phi).comp
    ((rateCut_measurable gamma₀).prodMk (rateCut_measurable gamma₁))
  obtain ⟨M,hM⟩ := (Set.finite_range (fun S : Finset k × Finset k => ‖Phi S‖)).bddAbove
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_uIoc]) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => hM (Set.mem_range_self _)

lemma scalar_rate_integrable (gamma u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t<gamma then (1:ℝ) else 0) volume u v := by
  have hm : Measurable (fun t : ℝ => if t<gamma then (1:ℝ) else 0) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  apply intervalIntegrable_iff.mpr
  apply Measure.integrableOn_of_bounded (M:=1) (by simp [Real.volume_uIoc]) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by split_ifs <;> norm_num

/-- Literal finite-rate layer identity for one scalar exponent. -/
lemma scalar_rate_integral (gamma beta : ℝ) (hgamma : 0 ≤ gamma) (hcap : gamma ≤ beta) :
    (∫ t in 0..beta, if t<gamma then (1:ℝ) else 0) = gamma := by
  have hbeta : 0 ≤ beta := hgamma.trans hcap
  rw [intervalIntegral.integral_of_le hbeta]
  have hfun : (fun t : ℝ => if t<gamma then (1:ℝ) else 0) =
      (Iio gamma).indicator (fun _ : ℝ => (1:ℝ)) := by
    ext t
    simp [Set.indicator, Set.mem_Iio]
  rw [hfun, setIntegral_indicator measurableSet_Iio]
  have hs : Ioc (0:ℝ) beta ∩ Iio gamma = Ioo 0 gamma := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h0,hb⟩,hg⟩; exact ⟨h0,hg⟩
    · rintro ⟨h0,hg⟩; exact ⟨⟨h0,(le_of_lt hg).trans hcap⟩,hg⟩
  rw [hs, setIntegral_const, Measure.real_def, Real.volume_Ioo]
  simp [hgamma]

/-- Exact input layer identity for an arbitrary finite complex spectral
representation, including zero rates and all intermediate rates. -/
theorem rate_input_integral (gamma : k → ℝ) (E : Matrix.unitaryGroup k ℂ)
    (C : Matrix k k ℂ) (beta : ℝ) (hgamma : ∀ i, 0 ≤ gamma i)
    (hcap : ∀ i, gamma i ≤ beta) :
    (∫ t in 0..beta, mass C (cutFrame E (rateCut gamma t))) =
      rTr (C*((E : Matrix k k ℂ)*diagonal (fun i => (gamma i:ℂ))*
        (E : Matrix k k ℂ)ᴴ)) := by
  have hp : (fun t => mass C (cutFrame E (rateCut gamma t))) =
      fun t => ∑ i, (((E : Matrix k k ℂ)ᴴ*C*(E : Matrix k k ℂ)) i i).re *
        (if t<gamma i then (1:ℝ) else 0) := by
    ext t
    rw [cutFrame_mass]
    simp [rateCut, Finset.sum_filter, mul_ite]
  rw [hp, intervalIntegral.integral_finsetSum]
  · unfold rTr
    rw [C149.ProfileIntegral.trace_mul_conj_diagonal]
    simp only [ Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,
      scalar_rate_integral (gamma i) beta (hgamma i) (hcap i)]
  · intro i _
    exact (scalar_rate_integrable (gamma i) 0 beta).const_mul _

/-- The actual input masses decrease with the threshold. Positivity of C,
not a block-diagonal preparation restriction, proves nestedness. -/
theorem rate_mass_antitone (gamma : k → ℝ) (E : Matrix.unitaryGroup k ℂ)
    (C : Matrix k k ℂ) (hC : C.PosSemidef) :
    Antitone (fun t => mass C (cutFrame E (rateCut gamma t))) := by
  intro s t hst
  change mass C (cutFrame E (rateCut gamma t)) ≤ mass C (cutFrame E (rateCut gamma s))
  rw [cutFrame_mass, cutFrame_mass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [rateCut, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt hst hi
  · intro i _ _
    exact (Complex.nonneg_iff.mp
      ((hC.conjTranspose_mul_mul_same (E : Matrix k k ℂ)).diag_nonneg (i:=i))).1

end C149.DRE43ThresholdSupport
