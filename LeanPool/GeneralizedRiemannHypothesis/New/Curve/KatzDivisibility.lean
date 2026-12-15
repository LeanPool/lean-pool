/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.LocalHeight.EulerAdditionFormula
public import LeanPool.GeneralizedRiemannHypothesis.New.Curve.FormalParameter

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known results stated on this proof's data: Sharpness of Katz's divisibility for invariant
derivatives on a CM formal group (known result; see Lib.General.Algebra.DepthBounds).

This file: Sharpness of Katz's divisibility, by a multiplicative inequality between jets. -/

@[expose] public section

namespace GRH

open Nat Finset IsLocalRing PowerSeries Real

/-- A limit to Katz's divisibility of jets (superadditivity). For d a prime ≡ 7 mod 8, every prime
p, ring map ι : ℂ → ℂ_p and n, some f ∈ 𝔬[[φ]] has |f⁽ⁿ⁾(0)|_p ≥ p^{(ρ_p − 1/(p−1))n}.

Known result: Sharpness of Katz's divisibility for invariant derivatives on a CM formal group. -/
lemma CMLattice.katz_divisibility_limit {d} [PrimeSevenModEight d] (C :
  CMLattice d) {p} [Fact p.Prime] [PadicPlace p] n : ∃ f ∈ C.phiSeriesRing,
  (p ^ (nonsplitWeight d p - 1 / (p - 1))) ^ n ≤ ‖n ! * f.coeff n‖ := by_contra fun _ ↦ by
  obtain ⟨⟨⟩, m, e, ϖ, θ, S, _, ⟨he, hϖ, -, π2, -, E, _, hT, hS⟩, -⟩ :=
    Prime.one_lt' p, C.phiSeriesRing.pow_mem C.isSeriesGenerator_translatedWpDeriv.generator_mem,
    C.exists_formal_parameter
  choose j _ H using (exists_monomial_max_norm_coeff C.phiSeriesRing rfl 1 <| .single () ·)
  let c n := ‖n ! * (taylorVia ιₚ C.translatedWpDeriv ^ j n ()).coeff n‖ /
    (p ^ (nonsplitWeight d p - 1 / (p - 1))) ^ n
  have hc k n : c (n + k) ≤ c n * c k := by
    obtain ⟨η, _, maximal⟩ := exists_monomial_max_norm_coeff
      (C.multiPhiRing !![1, 0; 0, 1]) rfl 1 (.single 0 n + .single 1 k)
    have h i := maximal _ (pow_mem C.translatedWpDeriv_add_mem_multiPhiRing i)
    simp_all only [one_div, norm_mul, not_exists, not_and, not_le, ne_eq, Finsupp.degree_single,
      mul_one, coeff_coeToMvPowerSeries, ↓Finsupp.prod_pow, univ_unique, PUnit.default_eq_unit,
      prod_singleton, Fin.isValue, isNilpotent_iff_eq_zero, constantCoeff_linearSeries, ← subst_pow,
      coeff_subst_linearSeries, Pi.one_apply, Finsupp.coe_add, Pi.add_apply, one_pow,
      prod_const_one, map_add, one_mul, Fin.prod_univ_two, Finsupp.single_eq_same, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add, norm_div,
      Function.comp, ge_iff_le]
    rw [MvPowerSeries.coeff_mul, sum_eq_single_of_mem (_, _) (by simp; rfl)] at h
    · simp only [fieldLt, fieldEq, fieldLe, Fin.isValue, coeff_subst_linearSeries, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.prod_univ_two,
      Finsupp.single_eq_same, one_pow, Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true,
      Finsupp.single_eq_of_ne, pow_zero, mul_one, Finsupp.degree_single, one_mul, factorial_zero,
      cast_one, cast_eq_zero, factorial_ne_zero, mul_div_cancel_left₀, zero_ne_one, norm_mul] at *
      have factorialsPositive : 0 < ‖(n ! : ℂ_[p])‖ * ‖(k ! : ℂ_[p])‖ := by
        have hn : (n ! : ℂ_[p]) ≠ 0 := by exact_mod_cast factorial_ne_zero n
        have hk : (k ! : ℂ_[p]) ≠ 0 := by exact_mod_cast factorial_ne_zero k
        exact mul_pos (norm_pos_iff.2 hn) (norm_pos_iff.2 hk)
      have numerator := (div_le_iff₀ factorialsPositive).mp (h (j (n + k) ()))
      have first := H n _ (m (η 0))
      have second := H k _ (m (η 1))
      have product := mul_le_mul first second (norm_nonneg _) (norm_nonneg _)
      have comparison := numerator.trans (mul_le_mul_of_nonneg_right product factorialsPositive.le)
      let b : ℝ := (p : ℝ) ^ (nonsplitWeight d p - ((p : ℝ) - 1)⁻¹)
      have scale := mul_le_mul_of_nonneg_left comparison
        (show 0 ≤ b ^ n * b ^ k by positivity)
      rw [pow_add]
      convert scale using 1 <;> simp only [b] <;> ring
    · simp only [fieldLt, fieldEq, fieldLe, Fin.isValue, coeff_subst_linearSeries, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.prod_univ_two, one_pow,
      Matrix.cons_val_one, one_mul, mul_one, mem_antidiagonal, Finsupp.ext_iff, Finsupp.coe_add,
      Pi.add_apply, Fin.forall_fin_two, Finsupp.single_eq_same, ne_eq, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add,
      _root_.mul_eq_zero, div_eq_zero_iff, pow_eq_zero_iff', true_and, cast_eq_zero,
      factorial_ne_zero, false_or, or_self, or_false, and_imp, Prod.forall, Prod.mk.injEq, not_and]
      at *
      omega
  have ⟨l, hl⟩ := Metric.tendsto_atTop.1 (@summable_of_sum_range_le c _ (by bound) fun _ ↦
    (le_div_iff₀' (by simp_all [field] : 0 < 1 - c n)).2 (by grw [one_sub_mul, sub_le_iff_le_add,
    mul_sum, ← hc, ← sum_range_add, ← le_add_self])).tendsto_atTop_zero ‖ϖ‖ (hϖ ▸ by bound)
  absurd (trunc l (S.map (residue _))).natDegree_comp (p := .X - .X ^ p ^ e)
  rw [eq_comm, (_ : Polynomial.comp .. = .X)]
  · simp_all only [one_div, norm_mul, not_exists, not_and, not_le, ne_eq, Finsupp.degree_single,
    mul_one, coeff_coeToMvPowerSeries, Finsupp.prod_pow, univ_unique, PUnit.default_eq_unit,
    prod_singleton, ge_iff_le, dist_zero_right, norm_eq_abs, Polynomial.natDegree_X,
    Polynomial.natDegree_pow, not_false_eq_true, Nat.one_lt_pow_iff,
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt, mul_eq_one, ne_of_gt, false_and]
  · simp_all only [one_div, norm_mul, not_exists, not_and, not_le, ne_eq, Finsupp.degree_single,
    mul_one, coeff_coeToMvPowerSeries, Finsupp.prod_pow, univ_unique, PUnit.default_eq_unit,
    prod_singleton, ge_iff_le, dist_zero_right, norm_eq_abs, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.pow_comp, ← Polynomial.coe_inj, Polynomial.coe_sub,
    Polynomial.coe_pow, Polynomial.coe_X]
    rw [← (_ : _ = Polynomial.toPowerSeries _)]
    · simpa [smul_eq_C_mul, (residue_eq_zero_iff _).2, π2.ne] using congr(map (residue _) $E)
    · ext k
      simp only [Polynomial.coeff_coe, coeff_trunc, PowerSeries.coeff_map]
      split
      · rfl
      · rename_i hk
        have small := hl k (by omega)
        contrapose! small
        apply_fun (‖coeff k ·‖) at hS
        simp only [cast_nonneg, ← rpow_mul_natCast, norm_mul, one_div, cast_add, not_lt, ne_eq,
          residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one,
          Decidable.not_not, coeff_rescale, norm_pow, neg_mul, ← PowerSeries.map.eq_1, map_smul,
          coeff_map, Subring.subtype_apply, smul_eq_mul, c, hϖ] at *
        rw [small, mul_one] at hS
        rw [abs_of_nonneg (by positivity)]
        grw [← hS, H, ← rpow_le_norm_factorial, mul_div_right_comm, ← rpow_sub] <;>
          (try ring_nf) <;> bound

end GRH
