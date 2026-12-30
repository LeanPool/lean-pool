/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Yongle Hu
-/
module

public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring
public import LeanPool.RoyStrongSix.CM.Basic

-- Ported from Guan–Hu, github.com/Thmoas-Guan/mathlib4_fork (branch ABS-Criterion-Project-new,
-- commit 0ff6e01f, Apache-2.0; arXiv:2510.24818). Changes: module syntax only, plus fixes marked
-- `PORT`.

/-!

# Polynomial Ring Over CM ring is CM

-/

@[expose] public section

namespace LeanPool

universe u

variable (R : Type u) [CommRing R]

section Polynomial

open RingTheory.Sequence _root_.IsLocalRing _root_.LeanPool.IsLocalRing _root_.Polynomial
open _root_.LeanPool.Polynomial _root_.Ideal _root_.LeanPool.Ideal

lemma Polynomial.exist_monic_mem {F : Type u} [Field F] {I : Ideal F[X]} (ne : I ≠ ⊥) :
    ∃ f ∈ I, f.Monic := by
  obtain ⟨g, gmem, gne⟩ : ∃ g ∈ I, g ≠ 0 := by
    by_contra!
    exact ne ((Submodule.eq_bot_iff I).mpr this)
  use C g.leadingCoeff⁻¹ * g
  refine ⟨mul_mem_left I (C g.leadingCoeff⁻¹) gmem, ?_⟩
  simpa [Monic] using inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr gne)

lemma Polynomial.localization_at_comap_maximal_isCM_isCM [IsNoetherianRing R]
    [IsCohenMacaulayLocalRing R] (p : Ideal R[X]) [p.IsPrime] (max : p.comap C = maximalIdeal R) :
    IsCohenMacaulayLocalRing (Localization.AtPrime p) := by
  apply isCohenMacaulayLocalRing_of_ringKrullDim_le_depth
  let q := (maximalIdeal R).map C
  have qle : q ≤ p := by simpa [q, ← max] using map_comap_le
  have ker : RingHom.ker (Polynomial.mapRingHom (IsLocalRing.residue R)) = q := by
    rw [Polynomial.ker_mapRingHom, IsLocalRing.ker_residue]  -- PORT
  have cm := (isCohenMacaulayLocalRing_def R).mp ‹_›
  have ne := (depth_ne_top (ModuleCat.of R R)).lt_top
  rw [depth_eq_sSup_length_regular] at cm ne ⊢
  rcases @ENat.sSup_mem_of_nonempty_of_lt_top _ (by
    use 0, []
    simpa using IsRegular.nil _ _ ) ne with ⟨rs, reg, mem, len⟩
  rw [← len] at cm
  simp only [← maximalIdeal_height_eq_ringKrullDim, WithBot.coe_inj] at cm
  have mem' : ∀ a ∈ (rs.map (algebraMap R (Localization.AtPrime p))),
    a ∈ maximalIdeal (Localization.AtPrime p) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro r hr
    rw [IsScalarTower.algebraMap_eq R R[X], RingHom.comp_apply]
    apply Ideal.mem_comap.mp
    rw [show comap (algebraMap R[X] (Localization.AtPrime p)) (maximalIdeal
      (Localization.AtPrime p))
        = p from IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p,  -- PORT
      ← Ideal.mem_comap, Polynomial.algebraMap_eq, max]
    exact mem r hr
  let _ : Module.Free R R[X] := inferInstance  -- PORT
  let _ : Module.Flat R (Localization.AtPrime p) := Module.Flat.trans R R[X] _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, WithBot.coe_le_coe]
  by_cases eq0 : p.map (Polynomial.mapRingHom (IsLocalRing.residue R)) = ⊥
  · have reg : IsRegular (Localization.AtPrime p)
      (rs.map (algebraMap R (Localization.AtPrime p))) := by
      refine ⟨IsWeaklyRegular.of_flat reg.toIsWeaklyRegular, ?_⟩
      simp only [smul_eq_mul, mul_top]
      apply (ne_top_of_le_ne_top (b := maximalIdeal _) IsPrime.ne_top' _).symm
      exact Ideal.span_le.mpr fun a ha => mem' a ha  -- PORT
    have eq : p = q := le_antisymm (by simpa [← ker, ← Ideal.map_eq_bot_iff_le_ker]) qle
    have ht1 : p.height ≤ (maximalIdeal R).height := by
      simpa [eq] using le_of_eq (height_map_maximalIdeal R)
    apply le_trans ht1 (le_sSup _)
    use (rs.map (algebraMap R (Localization.AtPrime p))), reg
    simpa [cm] using mem'
  · rcases exist_monic_mem eq0 with ⟨g, gmem, mong⟩
    have : g ∈ lifts (IsLocalRing.residue R) := map_surjective _ IsLocalRing.residue_surjective _
    rcases Polynomial.lifts_and_natDegree_eq_and_monic this mong with ⟨f, hf, deg, monf⟩
    have fmem : f ∈ p := by
      simp only [← hf, ← coe_mapRingHom, ← mem_comap] at gmem
      rw [comap_map_of_surjective' _ (map_surjective _ IsLocalRing.residue_surjective),
        sup_of_le_left (by simpa [ker_mapRingHom, ker_residue] using qle)] at gmem
      exact gmem
    have reg'' : IsWeaklyRegular R[X] (rs.map (algebraMap R R[X])) :=
        IsWeaklyRegular.of_flat reg.toIsWeaklyRegular
    have reg' : IsWeaklyRegular R[X] ((rs.map (algebraMap R R[X])) ++ [f]) := by
      refine ⟨fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
        Nat.lt_succ_iff] at hi
      rw [List.take_append_of_le_length hi]
      rcases lt_or_eq_of_le hi with lt|eq
      · simpa only [← List.getElem_append_left' lt [f]] using reg''.regular_mod_prev i lt
      · rw [List.getElem_concat_length eq, List.take_of_length_le (ge_of_eq eq), smul_eq_mul,
          mul_top, ← map_ofList, algebraMap_eq]
        let _ : Algebra R[X] (R ⧸ ofList rs)[X] := RingHom.toAlgebra
          (Polynomial.mapRingHom (Ideal.Quotient.mk _))
        apply (Equiv.isSMulRegular_congr (r := f) (s := f)
          (e := (Ideal.polynomialQuotientEquivQuotientPolynomial (ofList rs)).toEquiv)
          (fun x ↦ by
            change (ofList rs).polynomialQuotientEquivQuotientPolynomial
              (Polynomial.map (Ideal.Quotient.mk (ofList rs)) f * x) =
                f • (ofList rs).polynomialQuotientEquivQuotientPolynomial x
            rw [map_mul, Ideal.polynomialQuotientEquivQuotientPolynomial_map_mk]
            rfl)).mp
        apply IsSMulRegular.of_right_eq_zero_of_smul
        simpa [Algebra.smul_def, algebraMap_def, Quotient.algebraMap_eq, coe_mapRingHom]
          using (mem_nonZeroDivisors_iff.mp
            (monf.map (Ideal.Quotient.mk (ofList rs))).mem_nonZeroDivisors).1
    have mem'' : ∀ r ∈ (((rs.map (algebraMap R R[X])) ++ [f]).map
      (algebraMap R[X] (Localization.AtPrime p))), r ∈ maximalIdeal (Localization.AtPrime p) := by
      intro r hr
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
        List.mem_map, Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false,
        ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq] at hr
      rcases hr with isrs|isf
      · exact mem' _ (List.mem_map.mpr isrs)
      · simpa only [isf, ← mem_comap, IsLocalization.AtPrime.under_maximalIdeal _ p]
    have reg : IsRegular (Localization.AtPrime p)
      (((rs.map (algebraMap R R[X])) ++ [f]).map (algebraMap R[X] (Localization.AtPrime p))) := by
      refine ⟨IsWeaklyRegular.of_flat reg', ?_⟩
      simp only [smul_eq_mul, mul_top]
      apply (ne_top_of_le_ne_top (b := maximalIdeal _) IsPrime.ne_top' _).symm
      exact Ideal.span_le.mpr fun a ha => mem'' a ha  -- PORT
    have ht2 : p.height ≤ (maximalIdeal R).height + 1 := height_of_comap_eq_maximalIdeal R p max
    apply le_trans ht2 (le_sSup _)
    use ((rs.map (algebraMap R R[X])) ++ [f]).map (algebraMap R[X] (Localization.AtPrime p)), reg
    simpa [cm] using mem''

theorem Polynomial.isCM_of_isCM [IsNoetherianRing R] [IsCohenMacaulayRing R] :
    IsCohenMacaulayRing R[X] := by
  apply (isCohenMacaulayRing_def _).mpr (fun p hp ↦ ?_)
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let _ : Algebra R[X] S := algebra R (Localization.AtPrime q)
  have _ : IsLocalization pc S := {
    map_units x := by
      rcases x.property with ⟨y, mem, eq⟩
      apply IsUnit.of_mul_eq_one (C (Localization.mk 1 ⟨y, mem⟩))
      simp [← eq, S, ← map_mul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    surj z := by
      induction z using Polynomial.induction_on'
      · rename_i f g hf hg
        rcases hf with ⟨⟨x1, y1⟩, h1⟩
        rcases hg with ⟨⟨x2, y2⟩, h2⟩
        use (x2 * y1.val + x1 * y2.val, y1 * y2)
        simp only [Submonoid.coe_mul, map_mul, add_mul, map_add]
        nth_rw 4 [mul_comm]
        simp [← mul_assoc, h1, h2, add_comm]
      · rename_i n a
        rcases Localization.mkHom_surjective a with ⟨⟨x, y⟩, h⟩
        have : y.val ∉ q := y.property
        use ((monomial n) x, ⟨C y.val, by simpa [pc]⟩)
        simp only [← h, Localization.mkHom_apply, algebraMap_def, coe_mapRingHom, map_C, ←
          Localization.mk_one_eq_algebraMap, monomial_mul_C, map_monomial, S, Localization.mk_mul]
        congr 1
        apply Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
        simp [mul_comm]
    exists_of_eq {x y} eq := by
      have eq' (n : ℕ) : (algebraMap R (Localization.AtPrime q)) (x.coeff n) =
        (algebraMap R (Localization.AtPrime q)) (y.coeff n) := by
        simp only [algebraMap_def, coe_mapRingHom, S] at eq
        rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, eq]
        --simp `failed to synthesize FaithfulSMul R (Localization.AtPrime q)`
      let g : ℕ → q.primeCompl := fun n ↦ Classical.choose (IsLocalization.exists_of_eq (eq' n))
      have g_spec (n : ℕ) := Classical.choose_spec
        (IsLocalization.exists_of_eq (M := q.primeCompl) (eq' n))
      let s := ∏ n ∈ x.support ∪ y.support, g n  -- PORT
      have : s.val ∉ q := s.property
      use ⟨C s.val, by simpa [pc]⟩
      ext n
      simp only [coeff_C_mul, s]
      by_cases mem : n ∈ x.support ∪ y.support
      · rcases Finset.dvd_prod_of_mem g mem with ⟨t, ht⟩
        simp only [ht, Submonoid.coe_mul, mul_comm _ t.val, mul_assoc]
        rw [g_spec n]
      · simp only [Finset.mem_union, Polynomial.mem_support_iff, ne_eq, not_or, not_not] at mem
        simp [mem] }
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by  -- PORT
    rw [Set.disjoint_left]
    rintro a ⟨b, hb, rfl⟩ hap
    exact hb hap
  have : pS.IsPrime :=  IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  let _ := (isCohenMacaulayRing_def R).mp ‹_› q (comap_isPrime p C)
  have : comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      show comap (algebraMap R[X] S) (Ideal.map (algebraMap R[X] S) p) = p from
        IsLocalization.under_map_of_isPrime_disjoint pc S ‹_› disj,  -- PORT
      IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
    rfl
  let _ := localization_at_comap_maximal_isCM_isCM (Localization.AtPrime q) pS this
  exact isCohenMacaulayLocalRing_of_ringEquiv (R := Localization.AtPrime pS)  -- PORT
    (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv

theorem MvPolynomial.isCM_of_isCM [IsNoetherianRing R] [IsCohenMacaulayRing R] (n : ℕ) :
    IsCohenMacaulayRing (MvPolynomial (Fin n) R) := by
  induction n
  · exact isCohenMacaulayRing_of_ringEquiv (_root_.MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  · rename_i n ih
    let _ := Polynomial.isCM_of_isCM (MvPolynomial (Fin n) R)
    exact isCohenMacaulayRing_of_ringEquiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

end Polynomial

end LeanPool
