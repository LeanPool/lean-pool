/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.CM.KroneckerLimit.LogTheta

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion
translates (known result; see Lib.CM.LocalHeight.IntegralParameter).

This file: Integral series in the formal parameter along linear forms; Euler's addition formula. -/

@[expose] public section

namespace GRH

open MvPowerSeries Finset Fin

namespace CMLattice

variable {d} [PrimeSevenModEight d] {C : CMLattice d} {p} [Fact p.Prime] [PadicPlace p] {I X : Type}
  [Fintype I] [Fintype X] (μ : I → X → ℂ_[p])

attribute [scoped simp low] sum_univ_four PowerSeries.coe_substAlgHom

/-- The ring 𝔬[[φ(μ_i)]] of series over ℂ_p: integral power series in the series φ(∑_x μ_{i,x}
z_x), i ∈ I. -/
noncomputable def multiPhiRing := ((substAlgHom (a := (taylorVia ιₚ C.translatedWpDeriv).subst ∘
  linearSeries ∘ μ) (by simp)).toRingHom.comp (@seriesToCp p ..)).range

omit [PrimeSevenModEight d] in
lemma subst_mem_multiPhiRing {v} : v ∈ C.phiSeriesRing → ∀ i,
  v.subst (linearSeries (μ i)) ∈ C.multiPhiRing μ := fun ⟨g, e⟩ i ↦ e ▸ ⟨g.subst fun _ ↦ .X i, by
  simp (disch := simp) [map_subst, subst_comp_subst_apply, PowerSeries.subst_comp_subst_apply]; rfl⟩

/-- Euler's addition formula, integral form: read in ℂ_p, the series φ(u + w) lies in 𝔬[[φ(u),
φ(w)]]. -/
lemma translatedWpDeriv_add_mem_multiPhiRing :
  (taylorVia ιₚ C.translatedWpDeriv).subst (linearSeries 1) ∈ C.multiPhiRing !![1, 0; 0, 1] := by
  convert_to _ ∈ ?S
  let x i : ?S := ⟨_, subst_mem_multiPhiRing _ C.taylorVia_translatedWp_mem_phiSeriesRing i⟩
  let y i : ?S :=
    ⟨_, subst_mem_multiPhiRing _ C.isSeriesGenerator_translatedWpDeriv.generator_mem i⟩
  let a : ?S := ⟨_, .C ⟨_, C.norm_a₁_le_one⟩, rfl⟩
  have (i : Fin 2) := congr(($(C.taylorVia_curve_eq ιₚ)).toMvPowerSeries i)
  let m := univ.prod x
  have ⟨u, hu⟩ :=
      (@IsLocalRing.isUnit_one_sub_self_of_mem_nonunits ?S _ (LocalSubring.range _).isLocalRing
    m (by simpa [m, x, translatedWp] using ·.map (constantCoeff.domRestrict _))).exists_left_inv
  convert ((1 + m * u) ^ 2 * ((1 + m) * 1 ⬝ᵥ y - a * univ.prod y) + u ^ 3 * ((1 + 1 + 1 + m) *
    1 ⬝ᵥ x + a * a * m) * (x ⬝ᵥ y ∘ rev + a * m)).property
  apply_fun fun E ↦ (E.pderiv 0 - E.pderiv 1, E.rescale (↑))
  on_goal 1 => ext1
  on_goal 3 =>
    simp +zetaDelta only [map_add, map_pow, map_mul, PowerSeries.toMvPowerSeries_C, forall_fin_two,
      isValue, prod_univ_two, PowerSeries.subst, linearSeries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, sum_univ_two, one_smul, Matrix.cons_val_one,
      zero_smul, add_zero, zero_add, MulMemClass.mk_mul_mk, Subtype.ext_iff, Subring.coe_mul,
      AddSubgroupClass.coe_sub, OneMemClass.coe_one] at *
  on_goal 2 =>
    simp +zetaDelta only [map_add, map_pow, map_mul, PowerSeries.toMvPowerSeries_C, forall_fin_two,
      isValue, prod_univ_two, PowerSeries.subst, linearSeries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, sum_univ_two, one_smul, Matrix.cons_val_one,
      zero_smul, add_zero, zero_add, MulMemClass.mk_mul_mk, Subtype.ext_iff, Subring.coe_mul,
      AddSubgroupClass.coe_sub, OneMemClass.coe_one, Pi.one_apply, Matrix.vec2_dotProduct, one_mul,
      AddMemClass.mk_add_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      coe_substAlgHom, Function.comp_apply, map_C, Subring.subtype_apply, subst_C, rev_zero,
      reduceLast, reduceRev, Subring.coe_add, SubmonoidClass.coe_pow, map_one, map_sub] at *
  on_goal 1 =>
    simp +zetaDelta only [map_add, map_pow, map_mul, PowerSeries.toMvPowerSeries_C, forall_fin_two,
      isValue, prod_univ_two, PowerSeries.subst, linearSeries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, sum_univ_two, one_smul, Matrix.cons_val_one,
      zero_smul, add_zero, zero_add, MulMemClass.mk_mul_mk, Subtype.ext_iff, Subring.coe_mul,
      AddSubgroupClass.coe_sub, OneMemClass.coe_one, Pi.one_apply, constantCoeff_X, implies_true,
      hasSubst_of_constantCoeff_zero, pderiv_subst, univ_unique, PUnit.default_eq_unit,
      pderiv_X_self, ne_eq, one_ne_zero, not_false_eq_true, pderiv_X_of_ne, mul_one, sum_singleton,
      ← PowerSeries.derivative.eq_def, derivative_taylorVia_translatedWpDeriv, _root_.zero_ne_one,
      sub_self, Matrix.vec2_dotProduct, one_mul, AddMemClass.mk_add_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_comp, RingHom.coe_coe, coe_substAlgHom, Function.comp_apply, map_C,
      Subring.subtype_apply, subst_C, rev_zero, reduceLast, reduceRev, Subring.coe_add,
      SubmonoidClass.coe_pow, Derivation.leibniz, map_sub, mul_zero, sum_const_zero, smul_eq_mul,
      Derivation.map_one_eq_zero, derivative_taylorVia_translatedWp, pderiv_C,
      Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, Derivation.leibniz_of_mul_eq_one _
      congr(($hu).val), zero_sub, mul_neg, neg_mul, neg_neg, nsmul_eq_mul, Nat.cast_ofNat] at *
  · simp_all [← PowerSeries.subst.eq_def, ← PowerSeries.toMvPowerSeries_eq_subst, map_ofNat]
    grind
  · simp [rescale_eq_subst, subst_comp_subst_apply, ← Pi.zero_def, translatedWp, subst_add]
  · intro E F h
    ext D
    induction e : D 0 generalizing D with
    | zero => simpa [*] using congr(($h).2.coeff D)
    | succ =>
      simpa [coeff_pderiv, *, tsub_add_cancel_of_le, Nat.cast_add_one_ne_zero] using
        congr(($h).1.coeff (D - .single 0 1 :))

end CMLattice

end GRH
