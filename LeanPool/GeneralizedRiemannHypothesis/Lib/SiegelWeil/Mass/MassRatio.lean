/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.OneVector.OneVector

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Mass formula for unimodular hermitian lattices, ratio of consecutive masses. This
file gives only the ratio of consecutive masses in large rank, up to an explicit error uniform among
CM fields with enough roots of unity (so unramified over the real subfield), a splitting character
and a self-dual rank-one lattice. The proof uses Siegel's formula for vectors of norm one and a
Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass formula of Shimura, Duke
Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms with small class number
(2016), 4.2.7, 4.2.9.

This file: Ratio of consecutive masses of unimodular hermitian lattices, explicit error uniform in
field. -/

@[expose] public section

namespace GRH

open NumberField Real MeasureTheory Set stdLattice Matrix

private lemma norm_sub_one_le_of_split {v : NNReal} (hv : 0 < v) {x : ℂ} {m : ℕ} {r : ℝ} (hr : 0 ≤
    r)
    (b : ‖((v : ℝ) : ℂ) ^ m‖ₑ + ‖(x - 1) * ((v : ℝ) : ℂ) ^ m‖ₑ ≤
      ENNReal.ofReal (1 + r) * (v : ENNReal) ^ m) : ‖x - 1‖ ≤ r := by
  have positive : (0 : ℝ) < (v : ℝ) ^ m := by positivity
  have total := ENNReal.toReal_mono (by finiteness) b
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at total
  simp only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + r), norm_mul, norm_pow, Complex.norm_real,
    NNReal.norm_eq] at total
  exact le_of_mul_le_mul_right (by linarith) positive

/-- For a CM field E with Weil data, f infinite places and root discriminant rd: if 8f ≤ 2^u and
j ≥ 4u + 12, then log(mass_{j+1} / mass_j) differs from f·log(rd^{j+1/2} j! / (2π)^{j+1}) by
at most 2/2^u.

Known result: Mass formula for unimodular hermitian lattices: ratio of consecutive masses. -/
lemma abs_log_mass_ratio_sub_le E [Field.{0} E] [CMType E] [WeilData E] j u (hu : 8 * numInfPlaces
  E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) : |log (mass E (j + 1)) - log (mass E j) - numInfPlaces E *
  ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤ 2 / 2 ^ u := by
  have h := classSum_norm_eq (by simp; lia) (Kf E (Fin j ⊕ Unit)) (.indicator 1 (id (.symm
    ⟨isOpen_stdLattice, isCompact_stdLattice.isClosed⟩))) (fun _ k _ ↦
    if_congr (mulVec_mem_intVectors_iff k) rfl rfl)
    (.intro isCompact_stdLattice (by simp)) (star_one _) (by simp)
  erw [funext (ENNReal.coe_indicator _ _),
    withDensity_indicator_one isOpen_stdLattice.measurableSet] at h
  extract_lets F σ at h
  obtain ⟨z, massPositive, normCount, c, massLog⟩ := @idealZeta_intAdeles_pow_le E _ _ u.succ u 1
    (finrank_eq_two_mul_card_infinitePlace E ▸ by lia), mass_pos E j.succ,
    classSum_card_norm_one_eq_mass E j, (isOpen_codifferent E 1).measurableSet, congr(log ‖$(h.2)‖)
  obtain ⟨b, hF⟩ := (lintegral_add_compl (‖F ·‖ₑ) c).trans_le (lintegral_gauss_sum_le_idealZeta
    (le_two_of_pow_le_ofReal z) (by simp; lia) _),
    setIntegral_congr_fun (f := F) (μ := volume) c fun z k ↦ setIntegral_congr_fun
    isOpen_stdLattice.measurableSet fun x h ↦ congrArg _ (by simpa [← mul_add, ← star_dotProduct]
    using ((ψf_half _).trans (k _ (mul_mem (sub_mem (dot_mem h h) (one_mem _)) traceOneAdele_mem))))
  have count (g : Gf E (Fin j ⊕ Unit)) :
      (∑' x : Fin j ⊕ Unit → E,
        if star x ⬝ᵥ x = 1 ∧ ∀ i, (g.val.val⁻¹ *ᵥ (fun a ↦ algebraMap E (𝔸f E) (x a))) i ∈ Ô E
          then (1 : ℝ) else 0) =
        ↑{x | star x ⬝ᵥ x = 1 ∧
          ∀ i, (g.val.val⁻¹ *ᵥ (fun a ↦ algebraMap E (𝔸f E) (x a))) i ∈ Ô E}.ncard := by
    let S : Set (Fin j ⊕ Unit → E) := {x | star x ⬝ᵥ x = 1 ∧
      ∀ i, (g.val.val⁻¹ *ᵥ (fun a ↦ algebraMap E (𝔸f E) (x a))) i ∈ Ô E}
    calc
      _ = ∑' x, S.indicator (1 : (Fin j ⊕ Unit → E) → ℝ) x := by
        apply tsum_congr
        intro x
        simp only [S, Set.indicator, mem_ofPred_eq, Pi.one_apply]
      _ = (S.ncard : ℝ) := by rw [← tsum_subtype]; simp
  have count' (g : Gf E (Fin j ⊕ Unit)) := by
    simpa only [Sum.forall, Function.comp_apply] using count g
  simp only [coe_stdLattice, Circle.coe_one, integral_const, Measure.real, MeasurableSet.univ,
    Measure.restrict_apply, subset_univ, inf_of_le_right, volume_pi_pi, volume_Ô, Finset.prod_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, ENNReal.toReal_pow,
    ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_pow, mul_one, volume_codifferent,
    ENNReal.toReal_one, one_smul, Gf.coe_inv, coe_units_inv, LocallyConstant.indicator_apply,
    indicator, mem_pi, mem_univ, SetLike.mem_coe, forall_const, Sum.forall, FunLike.coe_one,
    Pi.one_apply, ← ite_and, NNReal.coe_tsum, apply_ite, NNReal.coe_one, NNReal.coe_zero, count',
    Complex.norm_real, norm_eq_abs, log_abs, classSum_stdRatPoints_eq_mass,
    abs_discr_eq_rootDiscr_pow, sqrt_sq_eq_abs, abs_pow, add_tsub_cancel_right, map_one,
    Complex.one_re, one_pow,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.norm_mul, sqrt_nonneg, abs_of_nonneg, Complex.norm_div, norm_pow, abs_pi,
    RCLike.norm_natCast, σ] at hF massLog h
  simp only [Gf.coe_inv, coe_units_inv, Sum.forall] at normCount
  simp only [normCount] at massLog h
  simp only [pow_one] at z
  obtain ⟨⟨x, hx⟩, _⟩ := mul_right_surjective₀ (hF.trans_ne (by simp)) (∫ z, F z), rootDiscr_pos E
  have massNonzero : (mass E j : ℂ) ≠ 0 := by
    exact_mod_cast (mass_pos E j).ne'
  have integralNonzero : (∫ z, F z) ≠ 0 := by
    intro zero
    have massIdentity := h.2
    rw [zero, mul_zero] at massIdentity
    exact massNonzero massIdentity
  have xNonzero : x ≠ 0 := fun zero ↦ integralNonzero (by simpa [zero] using hx.symm)
  have integralF : Integrable F := Integrable.of_integral_ne_zero integralNonzero
  grw [z, ← eNorm_integral_le_lintegral_eNorm, ← eNorm_integral_le_lintegral_eNorm] at b
  have volumePositive : 0 < volÔ E := by
    have := rootDiscr_pos E
    rw [← NNReal.coe_pos, volÔ_eq]
    positivity
  have bound : ‖x - 1‖ ≤ 2⁻¹ ^ u.succ := by
    refine norm_sub_one_le_of_split (m := j + 1) volumePositive (by positivity) ?_
    rw [setIntegral_compl c integralF, ← hx, hF] at b
    simpa only [← sub_one_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using b
  have logBound := Complex.norm_log_one_add_half_le_self (bound.trans (by
    rw [one_div]
    exact pow_le_of_le_one (by norm_num) (by norm_num) u.succ_ne_zero))
  clear b
  simp (disch := finiteness) [*, ← hx, volÔ_eq, pow_succ,
    add_mul, log_mul, log_div, log_sqrt] at *
  grind [x.log_re, x.log.abs_re_le_norm]

end GRH
