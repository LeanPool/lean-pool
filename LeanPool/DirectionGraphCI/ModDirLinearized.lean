/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModSubfield
public import LeanPool.DirectionGraphCI.ModDirRedei

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Linearized Projection and Uniform Line Sizes for the Finite-Field Direction Theorem

This module develops the intermediate machinery for the direction theorem of Blokhuis, Ball,
Brouwer, Storme, and Szőnyi (1999) and Ball (2003) over a finite field `F` of cardinality
`q = p ^ h` (`p = ringChar F`):

1. **Case `s = 1` lower bound (`FiniteField.case_s_eq_one_bound`)**: if
   `IsMaxDirectionPrimePow 0 f`, then `q + 3 ≤ 2 * (directionSet f).ncard`, via the derivative of
   `evalY d₀ (redeiPoly f)`.
2. **Upper bound (`FiniteField.upper_bound_of_one_lt_pow`)**: if `HasLineMultiplicityDvd s f` with
   `1 ≤ s`, then `(s - 1) * (directionSet f).ncard ≤ q - 1`.
3. **Uniform line intersection counts (`FiniteField.uniform_lineIntersectionCount_of_one_lt_pow`)**:
   if `HasLineMultiplicityDvd (p ^ e) f` with `1 ≤ e`, then along every direction `d`, all nonempty
   lines of slope `d` meet the graph of `f` in the exact same number of points.
4. **Existence of an exact-size direction and lower bound
   (`FiniteField.exists_dir_exact_lineSize_and_lower_bound`)**: if `IsMaxDirectionPrimePow e f` with
   `1 ≤ e` and `p ^ e < q`, then there exists `d₀ ∈ directionSet f` whose nonempty lines have size
   `p ^ e`, and `q / p ^ e + 1 ≤ (directionSet f).ncard`.
5. **Ball's linearized projection lemma (`FiniteField.exists_linearized_image_poly`)**: if
   `2 < s = p ^ e < q`, `f 0 = 0`, and `lineIntersectionCount f d 0 = s`, then there exists a
   subfield `K ≤ F` of size `s` and a `K`-linearized polynomial `u ∈ F[X]` of degree `q / s` whose
   roots are precisely `{f x - d * x | x : F}`.

## Main declarations

* `FiniteField.upper_bound_of_one_lt_pow`: `(s - 1) * N ≤ q - 1`.
* `FiniteField.case_s_eq_one_bound`: `q + 3 ≤ 2 * N` when `IsMaxDirectionPrimePow 0 f`.
* `FiniteField.uniform_lineIntersectionCount_of_one_lt_pow`: uniformity of nonempty line sizes.
* `FiniteField.exists_dir_exact_lineSize_and_lower_bound`: exact-size slope and `q / s + 1 ≤ N`.
* `FiniteField.exists_linearized_image_poly`: Ball's (2003) linearized projection polynomial `u`.
-/

@[expose] public section
open Polynomial

namespace FiniteField

section Linearized

variable {F : Type*} [Field F] [Finite F]

/-- Elementary `natCard` of a finite field as `ringChar F ^ Module.finrank (ZMod (ringChar F)) F`.
-/
private lemma natCard_eq_ringChar_pow_finrank' [Algebra (ZMod (ringChar F)) F] :
    Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]

/-- Upper bound `(s - 1) * N ≤ q - 1` whenever `HasLineMultiplicityDvd s f` with `1 ≤ s`. -/
theorem upper_bound_of_one_lt_pow {s : ℕ} {f : F → F}
    (hs : HasLineMultiplicityDvd s f) (hs1 : 1 ≤ s) :
    (s - 1) * (directionSet f).ncard ≤ Nat.card F - 1 := by
  classical
  let _ := Fintype.ofFinite F
  set Dfin : Finset F := Finset.univ.filter (fun d : F ↦ d ∈ directionSet f)
  have hDcard : Dfin.card = (directionSet f).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Dfin]
  let fib : F → Finset F := fun d ↦
    ((Finset.univ : Finset F).erase 0).filter (fun x : F ↦ f x - d * x = f 0)
  have hdisj : Set.PairwiseDisjoint (↑Dfin : Set F) fib := by
    intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₁).1).1
      have h1 : f x - d₁ * x = f 0 := (Finset.mem_filter.mp hx₁).2
      have h2 : f x - d₂ * x = f 0 := (Finset.mem_filter.mp hx₂).2
      have hsub : (d₁ - d₂) * x = 0 := by linear_combination -h1 + h2
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx0))
  have hfib_ge : ∀ d ∈ Dfin, s - 1 ≤ (fib d).card := by
    intro d hd
    have hdD : d ∈ directionSet f := (Finset.mem_filter.mp hd).2
    have hcount_pos : 0 < lineIntersectionCount f d (f 0) := by
      rw [lineIntersectionCount_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, by simp⟩
    have hge : s ≤ lineIntersectionCount f d (f 0) := Nat.le_of_dvd hcount_pos (hs d hdD (f 0))
    have hcard_eq : (fib d).card + 1 = lineIntersectionCount f d (f 0) := by
      have hset : (insert (0 : F) (fib d) : Finset F) =
          Finset.univ.filter (fun x : F ↦ f x - d * x = f 0) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and, fib]
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx]
      have h1 : (insert (0 : F) (fib d)).card = (fib d).card + 1 :=
        Finset.card_insert_of_notMem (by simp [fib])
      rw [← h1, hset, lineIntersectionCount_def, ← Set.ncard_coe_finset]
      congr 1; ext x; simp
    omega
  have hbi_sub : Dfin.biUnion fib ⊆ (Finset.univ : Finset F).erase 0 := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨d, _, hxd⟩; exact (Finset.mem_filter.mp hxd).1
  have hle : (Dfin.biUnion fib).card ≤ ((Finset.univ : Finset F).erase 0).card :=
    Finset.card_le_card hbi_sub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hle
  have hsum : (s - 1) * Dfin.card ≤ ∑ d ∈ Dfin, (fib d).card := by
    calc (s - 1) * Dfin.card = ∑ _d ∈ Dfin, (s - 1) := by simp [mul_comm]
      _ ≤ ∑ d ∈ Dfin, (fib d).card := Finset.sum_le_sum hfib_ge
  rw [hDcard] at hsum; exact hsum.trans hle

/-- Case 1 (`e = 0`, i.e. `s = 1`): if `IsMaxDirectionPrimePow 0 f`, then
`Nat.card F + 3 ≤ 2 * (directionSet f).ncard`. -/
theorem case_s_eq_one_bound {f : F → F} (hmax : IsMaxDirectionPrimePow 0 f) :
    Nat.card F + 3 ≤ 2 * (directionSet f).ncard := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set q := Nat.card F; set N := (directionSet f).ncard
  have hp : p.Prime := CharP.char_is_prime F p
  have hnotp : ¬ HasLineMultiplicityDvd p f := fun h ↦ by
    have hle := (isMaxDirectionPrimePow_iff.mp hmax).2 1 (by simpa [pow_one] using h)
    omega
  have hN2 : 2 ≤ N := by
    have hNpos : 0 < N := (Set.ncard_pos (Set.toFinite _)).mpr (directionSet_nonempty f)
    by_contra hlt
    have hq_dvd : HasLineMultiplicityDvd q f :=
      (hasLineMultiplicityDvd_natCard_iff_ncard_eq_one f).mpr (by omega)
    obtain ⟨h, _, hcard⟩ := FiniteField.card F p
    have hpq : p ∣ q := by
      change p ∣ Nat.card F; rw [Nat.card_eq_fintype_card, hcard]
      exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp h.pos)
    exact hnotp fun d hd c ↦ dvd_trans hpq (hq_dvd d hd c)
  have hex_d0 : ∃ d₀ ∈ directionSet f, Polynomial.derivative (evalY d₀ (redeiPoly f)) ≠ 0 := by
    have hex_c : ∃ d₀ ∈ directionSet f, ∃ c₀ : F, ¬ p ∣ lineIntersectionCount f d₀ c₀ := by
      by_contra hall; push Not at hall; exact hnotp hall
    obtain ⟨d₀, hd₀, c₀, hndvd⟩ := hex_c
    refine ⟨d₀, hd₀, fun h0 ↦ ?_⟩
    set g := evalY d₀ (redeiPoly f)
    set mc := lineIntersectionCount f d₀ c₀
    have hg_ne : g ≠ 0 := by
      change evalY d₀ (redeiPoly f) ≠ 0
      rw [evalY_redeiPoly]
      exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
    have hrm : g.rootMultiplicity c₀ = mc := rootMultiplicity_evalY_redeiPoly f d₀ c₀
    have hmc_pos : 0 < mc := Nat.pos_of_ne_zero fun h ↦ hndvd (h ▸ dvd_zero p)
    obtain ⟨Q, hQ⟩ : (Polynomial.X - Polynomial.C c₀) ^ mc ∣ g := by
      rw [← hrm]; exact Polynomial.pow_rootMultiplicity_dvd g c₀
    have hQc : Q.eval c₀ ≠ 0 := fun hQ0 ↦ by
      rcases Polynomial.dvd_iff_isRoot.mpr hQ0 with ⟨Q', rfl⟩
      have hdvd1 : (Polynomial.X - Polynomial.C c₀) ^ (mc + 1) ∣ g :=
        ⟨Q', by rw [hQ, pow_succ]; ring⟩
      have hle := (Polynomial.le_rootMultiplicity_iff hg_ne).mpr hdvd1
      omega
    have hd : Polynomial.derivative g =
        Polynomial.C (mc : F) * (Polynomial.X - Polynomial.C c₀) ^ (mc - 1) * Q +
        (Polynomial.X - Polynomial.C c₀) ^ mc * Polynomial.derivative Q := by
      rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
        mul_one]
    rw [h0] at hd
    have hfac : (Polynomial.X - Polynomial.C c₀) ^ (mc - 1) *
        (Polynomial.C (mc : F) * Q +
          (Polynomial.X - Polynomial.C c₀) * Polynomial.derivative Q) = 0 := by
      have hpow : (Polynomial.X - Polynomial.C c₀) ^ mc =
          (Polynomial.X - Polynomial.C c₀) ^ (mc - 1) * (Polynomial.X - Polynomial.C c₀) := by
        rw [← pow_succ, Nat.sub_add_cancel hmc_pos]
      rw [hpow] at hd; linear_combination -hd
    have hterm := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c₀))
    have hev := congrArg (Polynomial.eval c₀) hterm
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero, Polynomial.eval_zero] at hev
    exact hndvd ((CharP.cast_eq_zero_iff F p mc).mp ((mul_eq_zero.mp hev).resolve_right hQc))
  obtain ⟨R, hdecomp, _, _, _, hR_zero2⟩ := exists_redeiPoly_decomposition f
  obtain ⟨d₀, hd₀, hderiv_ne⟩ := hex_d0
  set g := evalY d₀ (redeiPoly f)
  set r₀ := evalY d₀ R
  set m₀ := (nonDirectionPoly f).eval d₀
  have hm₀ : m₀ ≠ 0 := eval_nonDirectionPoly_ne_zero hd₀
  have hg_eq : g = Polynomial.X ^ q - Polynomial.X + Polynomial.C m₀ * r₀ := by
    have h1 := congrArg (evalY d₀) hdecomp
    rw [map_add, map_sub, map_mul, map_pow, evalY_X, evalY_C] at h1
    exact h1
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, add_zero] at hg_eq
    exact (notMem_directionSet_iff_evalY_redeiPoly f d₀).mpr hg_eq hd₀
  have hr₀_deg : r₀.natDegree ≤ N - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_evalY, hR_zero2 i (by omega) (by omega), Polynomial.eval_zero]
  have hderiv_eq : Polynomial.derivative g = -1 + Polynomial.C m₀ * Polynomial.derivative r₀ := by
    rw [hg_eq, map_add, Polynomial.derivative_C_mul]
    have h1 := hasseDeriv_one_X_pow_natCard_sub_X (F := F) (R := F)
    rw [Polynomial.hasseDeriv_one'] at h1
    rw [h1]
  have hderiv_deg : (Polynomial.derivative g).natDegree ≤ N - 2 := by
    rw [hderiv_eq]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le r₀).trans
      (by omega))
  set S : Finset F := Finset.univ.filter (fun c : F ↦ 0 < lineIntersectionCount f d₀ c)
  set L : Polynomial F := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  set K : Polynomial F := ∏ c ∈ S, (Polynomial.X - Polynomial.C c) ^
    (lineIntersectionCount f d₀ c - if p ∣ lineIntersectionCount f d₀ c then 0 else 1)
  have hL_dvd_g : L ∣ g := by
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
      (fun c hc ↦ ?_)
    have hpos : 0 < lineIntersectionCount f d₀ c := (Finset.mem_filter.mp hc).2
    have hrm : g.rootMultiplicity c = lineIntersectionCount f d₀ c :=
      rootMultiplicity_evalY_redeiPoly f d₀ c
    have hdvd1 : (Polynomial.X - Polynomial.C c) ^ 1 ∣ g :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ g.rootMultiplicity c))
        (Polynomial.pow_rootMultiplicity_dvd g c)
    simpa [pow_one] using hdvd1
  have hL_dvd_Xq : L ∣ (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
    rw [← prod_X_sub_C_eq_X_pow_natCard_sub_X]
    exact Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)
  have hL_dvd_r₀ : L ∣ r₀ := by
    have h1 : L ∣ Polynomial.C m₀ * r₀ := by
      have : Polynomial.C m₀ * r₀ = g - (Polynomial.X ^ q - Polynomial.X) := by
        linear_combination -hg_eq
      rw [this]; exact dvd_sub hL_dvd_g hL_dvd_Xq
    rcases h1 with ⟨u, hu⟩
    refine ⟨Polynomial.C m₀⁻¹ * u, ?_⟩
    have hinv : Polynomial.C m₀⁻¹ * (Polynomial.C m₀ * r₀) = r₀ := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm₀, map_one, one_mul]
    rw [← hinv, hu]; ring
  have hL_deg : L.natDegree ≤ N - 1 :=
    (Polynomial.natDegree_le_of_dvd hL_dvd_r₀ hr₀_ne).trans hr₀_deg
  have hK_dvd : K ∣ Polynomial.derivative g := by
    refine Finset.prod_dvd_of_coprime ?_ fun c hc ↦ ?_
    · intro a _ b _ hab
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
    · set mc := lineIntersectionCount f d₀ c
      have hrm : g.rootMultiplicity c = mc := rootMultiplicity_evalY_redeiPoly f d₀ c
      obtain ⟨Q, hQ⟩ : (Polynomial.X - Polynomial.C c) ^ mc ∣ g := by
        rw [← hrm]; exact Polynomial.pow_rootMultiplicity_dvd g c
      have hd : Polynomial.derivative g =
          Polynomial.C (mc : F) * (Polynomial.X - Polynomial.C c) ^ (mc - 1) * Q +
          (Polynomial.X - Polynomial.C c) ^ mc * Polynomial.derivative Q := by
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
          mul_one]
      rw [hd]
      by_cases hp_dvd : p ∣ mc
      · rw [ite_eq_left hp_dvd, Nat.sub_zero]
        have hmc0 : (mc : F) = 0 := (CharP.cast_eq_zero_iff F p mc).mpr hp_dvd
        rw [hmc0, map_zero, zero_mul, zero_mul, zero_add]
        exact dvd_mul_right _ _
      · rw [ite_eq_right hp_dvd]
        have h1 : (Polynomial.X - Polynomial.C c) ^ (mc - 1) ∣
            (Polynomial.X - Polynomial.C c) ^ mc := pow_dvd_pow _ (Nat.sub_le mc 1)
        have h2 : (Polynomial.X - Polynomial.C c) ^ (mc - 1) ∣
            Polynomial.C (mc : F) * (Polynomial.X - Polynomial.C c) ^ (mc - 1) * Q :=
          ⟨Polynomial.C (mc : F) * Q, by ring⟩
        exact dvd_add h2 (dvd_mul_of_dvd_left h1 _)
  have hK_deg : K.natDegree ≤ N - 2 :=
    (Polynomial.natDegree_le_of_dvd hK_dvd hderiv_ne).trans hderiv_deg
  have hL_card : L.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c]; simp
  have hK_card : K.natDegree =
      ∑ c ∈ S,
        (lineIntersectionCount f d₀ c - if p ∣ lineIntersectionCount f d₀ c then 0 else 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ ↦ (Polynomial.monic_X_sub_C c).pow _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_q : ∑ c ∈ S, lineIntersectionCount f d₀ c = q := by
    rw [Finset.sum_subset (Finset.subset_univ S)]
    · exact sum_lineIntersectionCount f d₀
    · intro c _ hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      exact hc
  have hsum_le : q ≤ L.natDegree + K.natDegree := by
    rw [← hsum_q, hL_card, hK_card, show S.card = ∑ _c ∈ S, 1 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    split_ifs <;> omega
  omega

/-- For any function `f : F → F` with `HasLineMultiplicityDvd (ringChar F ^ e) f` and `1 ≤ e`,
if `R` is a Rédei quotient `redeiPoly f = X^q - X + C (nonDirectionPoly f) * R` with
`(R.coeff i).natDegree ≤ N - 1 - i` for `i ≥ 2`, then `R.coeff i = 0` for all `i ≥ 2` not
divisible by `ringChar F ^ e`. -/
private lemma redeiQuot_coeff_eq_zero_of_not_dvd {e : ℕ} {f : F → F} {R : (Polynomial F)[X]}
    (he : HasLineMultiplicityDvd (ringChar F ^ e) f)
    (hdecomp : redeiPoly f =
      Polynomial.X ^ Nat.card F - Polynomial.X + Polynomial.C (nonDirectionPoly f) * R)
    (hdeg2 : ∀ i : ℕ, 2 ≤ i → (R.coeff i).natDegree ≤ (directionSet f).ncard - 1 - i)
    (hzero2 : ∀ i : ℕ, 2 ≤ i → (directionSet f).ncard ≤ i → R.coeff i = 0)
    {i : ℕ} (hi2 : 2 ≤ i) (hndvd : ¬ ringChar F ^ e ∣ i) : R.coeff i = 0 := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set s := p ^ e; set q := Nat.card F; set N := (directionSet f).ncard
  have hp : p.Prime := CharP.char_is_prime F p
  by_cases hiN : N ≤ i
  · exact hzero2 i hi2 hiN
  · have hroots : ∀ d ∈ directionSet f, (R.coeff i).eval d = 0 := by
      intro d hd
      obtain ⟨g, hg⟩ := (hasLineMultiplicityDvd_iff_exists_pow s f).mp he d hd
      have hH_coeff : (evalY d (redeiPoly f)).coeff i = 0 := by
        have hhd := (exists_pow_iff_forall_hasseDeriv_eq_zero e (evalY d (redeiPoly f))).mp ⟨g, hg⟩
        exact (forall_hasseDeriv_eq_zero_iff_coeff_eq_zero hp e _).mp hhd i hndvd
      have hiq : i < q := by
        have hNq : N ≤ q := by
          have := Set.ncard_le_ncard (Set.subset_univ (directionSet f)) (Set.toFinite _)
          rwa [Set.ncard_univ] at this
        omega
      have hev := congrArg (fun P : (Polynomial F)[X] ↦ (evalY d P).coeff i) hdecomp
      rw [hH_coeff, map_add, map_sub, map_mul, map_pow, evalY_X, evalY_C, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul,
        coeff_evalY, ite_eq_right (Nat.ne_of_lt hiq), ite_eq_right (show (1 : ℕ) ≠ i by omega),
        sub_self, zero_add] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (eval_nonDirectionPoly_ne_zero hd)
    by_contra hne
    have hdeg_le : (R.coeff i).natDegree < N := by
      have h1 := hdeg2 i hi2; omega
    set Dfin : Finset F := Finset.univ.filter (fun d : F ↦ d ∈ directionSet f)
    have hDcard : Dfin.card = N := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Dfin]
    have hle_roots : Dfin.card ≤ (R.coeff i).roots.card := by
      have hsub : Dfin.val ⊆ (R.coeff i).roots := fun d hd ↦
        (Polynomial.mem_roots hne).mpr (hroots d (Finset.mem_filter.mp hd).2)
      exact Multiset.card_le_card ((Multiset.le_iff_subset Dfin.nodup).mpr hsub)
    have hcard_le : (R.coeff i).roots.card ≤ (R.coeff i).natDegree := Polynomial.card_roots' _
    omega

/-- Shifting `f` to `g_b x := f (x + b) - f b` shifts `redeiPoly` by substituting
`X ↦ X + C (C (f b) - C b * Y)`. -/
private lemma redeiPoly_shift (f : F → F) (b : F) :
    redeiPoly (fun x ↦ f (x + b) - f b) =
      (redeiPoly f).comp (Polynomial.X + Polynomial.C (Polynomial.C (f b) -
        Polynomial.C b * Polynomial.X)) := by
  let _ := Fintype.ofFinite F
  rw [redeiPoly_eq_prod, redeiPoly_eq_prod, Polynomial.prod_comp]
  refine Fintype.prod_equiv (Equiv.addRight b) _ _ fun x ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  change Polynomial.X -
      Polynomial.C (Polynomial.C (f (x + b) - f b) - Polynomial.C x * Polynomial.X) =
    Polynomial.X + Polynomial.C (Polynomial.C (f b) - Polynomial.C b * Polynomial.X) -
      Polynomial.C (Polynomial.C (f (x + b)) - Polynomial.C (x + b) * Polynomial.X)
  simp only [map_sub, map_add, map_mul]
  ring

/-- For `s = p ^ e ≥ 2`, if a polynomial `P ∈ R[X]` over a ring `R` of characteristic `p` has
`P.coeff i = 0` for all `i ≥ 2` not divisible by `s`, then `(P.comp (X + C z)).coeff 1 = P.coeff 1`.
-/
private lemma coeff_one_comp_X_add_C_eq {R : Type*} [CommRing R] {p e : ℕ} (hp : p.Prime)
    [CharP R p] (he : 1 ≤ e) (P : Polynomial R)
    (hP : ∀ i : ℕ, 2 ≤ i → ¬ p ^ e ∣ i → P.coeff i = 0) (z : R) :
    (P.comp (Polynomial.X + Polynomial.C z)).coeff 1 = P.coeff 1 := by
  have hs2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hterm : ∀ i : ℕ,
      ((Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C z)).coeff 1 =
      if i = 1 then P.coeff 1 else 0 := by
    intro i
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = 1
      · subst hi1; simp
      · rw [ite_eq_right hi1]
        by_cases hdvd : p ^ e ∣ i
        · rcases hdvd with ⟨k, rfl⟩
          have : Fact p.Prime := ⟨hp⟩
          have hpow : (Polynomial.X + Polynomial.C z) ^ (p ^ e) =
              Polynomial.X ^ (p ^ e) + Polynomial.C (z ^ (p ^ e)) := by
            rw [add_pow_char_pow (R := Polynomial R) (Polynomial.X : Polynomial R) (Polynomial.C z)
              p e, map_pow]
          rw [pow_mul, hpow]
          have hexp : (Polynomial.X ^ (p ^ e) + Polynomial.C (z ^ (p ^ e))) ^ k =
              Polynomial.expand R (p ^ e) ((Polynomial.X + Polynomial.C (z ^ (p ^ e))) ^ k) := by
            simp [map_pow, map_add, Polynomial.expand_X, Polynomial.expand_C]
          rw [hexp, Polynomial.coeff_C_mul, Polynomial.coeff_expand (pow_pos hp.pos e)]
          have hndvd1 : ¬ p ^ e ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega)
          rw [ite_eq_right hndvd1, mul_zero]
        · rw [hP i (by omega) hdvd, map_zero, zero_mul, Polynomial.coeff_zero]
  have hsum := congrArg (fun Q : Polynomial R ↦ (Q.comp (Polynomial.X + Polynomial.C z)).coeff 1)
    (Polynomial.as_sum_range_C_mul_X_pow P)
  have hcomp_sum : (∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C z) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C z) := by
    induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]
  rw [hcomp_sum, Polynomial.finsetSum_coeff] at hsum
  rw [hsum]
  simp_rw [hterm]
  by_cases h1 : 1 < P.natDegree + 1
  · rw [Finset.sum_eq_single 1 (fun b _ hb ↦ ite_eq_right hb)
      (fun h' ↦ absurd (Finset.mem_range.mpr h1) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hb1 : b = 1 ↦ by
      rw [Finset.mem_range] at hb; omega)]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- For `g : F → F` with `g 0 = 0`, the `X^1`-coefficient of `redeiPoly g` is
`∏ a ∈ univ.erase 0, (C a * Y - C (g a))`, and the root multiplicity of `d` in
`(redeiPoly g).coeff 1` is `lineIntersectionCount g d 0 - 1`. -/
private lemma rootMultiplicity_coeff_one_redeiPoly {g : F → F} (hg0 : g 0 = 0) (d : F) :
    ((redeiPoly g).coeff 1).rootMultiplicity d = lineIntersectionCount g d 0 - 1 := by
  classical
  let _ := Fintype.ofFinite F
  have hsplit : redeiPoly g = Polynomial.X *
      ∏ a ∈ (Finset.univ : Finset F).erase 0,
        (Polynomial.X - Polynomial.C (Polynomial.C (g a) - Polynomial.C a * Polynomial.X)) := by
    rw [redeiPoly_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    simp [hg0]
  have hc1 : (redeiPoly g).coeff 1 =
      ∏ a ∈ (Finset.univ : Finset F).erase 0,
        (Polynomial.C a * Polynomial.X - Polynomial.C (g a)) := by
    rw [hsplit, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hc1]
  have hfac : ∀ a ∈ (Finset.univ : Finset F).erase 0,
      Polynomial.C a * Polynomial.X - Polynomial.C (g a) =
        Polynomial.C a * (Polynomial.X - Polynomial.C (g a / a)) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ ha0]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hc_ne : (∏ a ∈ (Finset.univ : Finset F).erase 0, Polynomial.C a : Polynomial F) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha ↦ Polynomial.C_ne_zero.mpr (Finset.mem_erase.mp ha).1
  have hp_ne : (∏ a ∈ (Finset.univ : Finset F).erase 0,
      (Polynomial.X - Polynomial.C (g a / a)) : Polynomial F) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne hp_ne)]
  have hrm_c :
      (∏ a ∈ (Finset.univ : Finset F).erase 0, Polynomial.C a : Polynomial F).rootMultiplicity d =
      0 := by
    rw [← map_prod]
    exact Polynomial.rootMultiplicity_C _ _
  rw [hrm_c, zero_add]
  have hrm_prod : ∀ (S : Finset F),
      (∏ a ∈ S, (Polynomial.X - Polynomial.C (g a / a))).rootMultiplicity d =
        (S.filter fun a ↦ g a / a = d).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hne1 : Polynomial.X - Polynomial.C (g a / a) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne2 : (∏ b ∈ S, (Polynomial.X - Polynomial.C (g b / b))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b _ ↦ Polynomial.X_sub_C_ne_zero _
      rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
        Polynomial.rootMultiplicity_X_sub_C, ih, Finset.filter_insert]
      by_cases hga : g a / a = d
      · rw [ite_eq_left hga.symm, ite_eq_left hga,
          Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1)]
        omega
      · rw [ite_eq_right (Ne.symm hga), ite_eq_right hga, zero_add]
  rw [hrm_prod]
  have hset_eq : (insert (0 : F) (((Finset.univ : Finset F).erase 0).filter
      fun a ↦ g a / a = d) : Finset F) = Finset.univ.filter (fun a : F ↦ g a - d * a = 0) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    by_cases ha0 : a = 0
    · subst ha0; simp [hg0]
    · simp only [ha0, false_or, ne_eq, not_false_eq_true, true_and, div_eq_iff ha0, sub_eq_zero]
  have h0not : (0 : F) ∉ ((Finset.univ : Finset F).erase 0).filter (fun a ↦ g a / a = d) := by
    simp
  have hcard : (insert (0 : F) (((Finset.univ : Finset F).erase 0).filter
      fun a ↦ g a / a = d)).card = lineIntersectionCount g d 0 := by
    rw [hset_eq, lineIntersectionCount_def, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  rw [Finset.card_insert_of_notMem h0not] at hcard
  omega

/-- **Derived uniformity of nonempty line intersection counts.**
If `HasLineMultiplicityDvd (p ^ e) f` with `1 ≤ e`, all nonempty lines of a fixed slope `d`
meet the graph of `f` in the same number of points. -/
theorem uniform_lineIntersectionCount_of_one_lt_pow {e : ℕ} {f : F → F}
    (he : HasLineMultiplicityDvd (ringChar F ^ e) f) (he1 : 1 ≤ e) (d : F) :
    ∀ x y : F,
      lineIntersectionCount f d (f x - d * x) = lineIntersectionCount f d (f y - d * y) := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set s := p ^ e; set q := Nat.card F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨R, hdecomp, _, _, hdeg2, hzero2⟩ := exists_redeiPoly_decomposition f
  have hH_coeff : ∀ i : ℕ, 2 ≤ i → ¬ s ∣ i → (redeiPoly f).coeff i = 0 := by
    intro i hi2 hndvd
    have hRi : R.coeff i = 0 := redeiQuot_coeff_eq_zero_of_not_dvd he hdecomp hdeg2 hzero2 hi2 hndvd
    by_cases hiq : i = q
    · subst hiq
      exact absurd (hasLineMultiplicityDvd_dvd_natCard he) hndvd
    · rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C_mul, hRi, mul_zero, add_zero,
        ite_eq_right hiq, ite_eq_right (show (1 : ℕ) ≠ i by omega), sub_self]
  have hshift_eq : ∀ b : F, ((redeiPoly (fun x ↦ f (x + b) - f b)).coeff 1) =
      (redeiPoly f).coeff 1 := by
    intro b
    rw [redeiPoly_shift]
    have : CharP (Polynomial F) p := Polynomial.charP
    exact coeff_one_comp_X_add_C_eq hp he1 (redeiPoly f) hH_coeff _
  have hcount_shift : ∀ b : F,
      lineIntersectionCount (fun x ↦ f (x + b) - f b) d 0 =
        lineIntersectionCount f d (f b - d * b) := by
    intro b
    rw [lineIntersectionCount_def, lineIntersectionCount_def]
    refine Set.ncard_congr (fun x _ ↦ x + b)
      (fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; linear_combination hx)
      (fun x₁ x₂ _ _ h ↦ add_right_cancel h)
      (fun z hz ↦ ⟨z - b, by
        simp only [Set.mem_ofPred_eq] at hz ⊢; rw [sub_add_cancel]; linear_combination hz,
        sub_add_cancel z b⟩)
  intro x y
  have hx : ((redeiPoly (fun t ↦ f (t + x) - f x)).coeff 1).rootMultiplicity d =
      lineIntersectionCount f d (f x - d * x) - 1 := by
    rw [rootMultiplicity_coeff_one_redeiPoly (by simp) d, hcount_shift x]
  have hy : ((redeiPoly (fun t ↦ f (t + y) - f y)).coeff 1).rootMultiplicity d =
      lineIntersectionCount f d (f y - d * y) - 1 := by
    rw [rootMultiplicity_coeff_one_redeiPoly (by simp) d, hcount_shift y]
  rw [hshift_eq x] at hx; rw [hshift_eq y] at hy
  have hpos_x : 0 < lineIntersectionCount f d (f x - d * x) := by
    rw [lineIntersectionCount_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, rfl⟩
  have hpos_y : 0 < lineIntersectionCount f d (f y - d * y) := by
    rw [lineIntersectionCount_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, rfl⟩
  omega

/-- **Lower bound (Ball 2003, Theorem 1.1)**: for maximal multiplicity `s = p ^ e` with
`1 ≤ e` and `s < q`, the direction count is at least `q / s + 1`. This includes the case `s = 2`
left open for this bound by Blokhuis, Ball, Brouwer, Storme, and Szőnyi (1999).
The proof also produces a direction whose nonempty lines meet the graph in exactly `s` points.

See [Ball (2003)](https://web.mat.upc.edu/simeon.michael.ball/hassedirection.pdf).
-/
theorem exists_dir_exact_lineSize_and_lower_bound {e : ℕ} {f : F → F}
    (hmax : IsMaxDirectionPrimePow e f) (he1 : 1 ≤ e) (hlt : ringChar F ^ e < Nat.card F) :
    (∃ d₀ ∈ directionSet f, lineIntersectionCount f d₀ (f 0) = ringChar F ^ e) ∧
      Nat.card F / ringChar F ^ e + 1 ≤ (directionSet f).ncard := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set s := p ^ e; set q := Nat.card F; set N := (directionSet f).ncard
  have hp : p.Prime := CharP.char_is_prime F p
  have he : HasLineMultiplicityDvd s f := (isMaxDirectionPrimePow_iff.mp hmax).1
  have hs_pos : 0 < s := pow_pos hp.pos e
  have hkd_pow : ∀ d ∈ directionSet f, ∃ t : ℕ, lineIntersectionCount f d (f 0) = p ^ t := by
    intro d _
    set S : Finset F := Finset.univ.filter (fun c : F ↦ 0 < lineIntersectionCount f d c)
    have hconst : ∀ c ∈ S, lineIntersectionCount f d c = lineIntersectionCount f d (f 0) := by
      intro c hc
      have hpos : 0 < lineIntersectionCount f d c := (Finset.mem_filter.mp hc).2
      rw [lineIntersectionCount_def] at hpos
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      have hcx : c = f x - d * x := (Set.mem_ofPred_eq.mp hx).symm
      rw [hcx]; simpa using uniform_lineIntersectionCount_of_one_lt_pow he he1 d x 0
    have hsum : ∑ c ∈ S, lineIntersectionCount f d c = q := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · exact sum_lineIntersectionCount f d
      · intro c _ hc
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
        exact hc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    have hdvd_q : lineIntersectionCount f d (f 0) ∣ q := ⟨S.card, by linarith⟩
    obtain ⟨h, _, hcard⟩ := FiniteField.card F p
    have hdvd_pow : lineIntersectionCount f d (f 0) ∣ p ^ (h : ℕ) := by
      have hqh : q = p ^ (h : ℕ) := by
        change Nat.card F = _; rw [Nat.card_eq_fintype_card]; exact hcard
      rwa [hqh] at hdvd_q
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
    exact ⟨t, ht⟩
  have hex_d0 : ∃ d₀ ∈ directionSet f, lineIntersectionCount f d₀ (f 0) = s := by
    by_contra hall
    push Not at hall
    have he_succ : HasLineMultiplicityDvd (p ^ (e + 1)) f := by
      intro d hd c
      by_cases hc : lineIntersectionCount f d c = 0
      · rw [hc]; exact dvd_zero _
      · have hpos : 0 < lineIntersectionCount f d c := Nat.pos_of_ne_zero hc
        rw [lineIntersectionCount_def] at hpos
        obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        have heqc : lineIntersectionCount f d c = lineIntersectionCount f d (f 0) := by
          have hcx : c = f x - d * x := (Set.mem_ofPred_eq.mp hx).symm
          rw [hcx]; simpa using uniform_lineIntersectionCount_of_one_lt_pow he he1 d x 0
        rw [heqc]
        obtain ⟨t, ht⟩ := hkd_pow d hd
        have hdvd_s : p ^ e ∣ p ^ t := by rw [← ht]; exact he d hd (f 0)
        have hle_t : e ≤ t := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_s
        have hne_t : t ≠ e := fun h ↦ hall d hd (ht.trans (congrArg (p ^ ·) h))
        rw [ht]; exact pow_dvd_pow p (by omega)
    have hle := (isMaxDirectionPrimePow_iff.mp hmax).2 (e + 1) he_succ
    omega
  obtain ⟨d₀, hd₀, hkd₀⟩ := hex_d0
  refine ⟨⟨d₀, hd₀, hkd₀⟩, ?_⟩
  have hN2 : 2 ≤ N := by
    have hNpos : 0 < N := (Set.ncard_pos (Set.toFinite _)).mpr (directionSet_nonempty f)
    by_contra hlt2
    have hq_dvd : HasLineMultiplicityDvd q f :=
      (hasLineMultiplicityDvd_natCard_iff_ncard_eq_one f).mpr (by omega)
    have hq_le : q ≤ s := by
      have hpos : 0 < lineIntersectionCount f d₀ (f 0) := by rw [hkd₀]; exact hs_pos
      rw [← hkd₀]; exact Nat.le_of_dvd hpos (hq_dvd d₀ hd₀ (f 0))
    omega
  obtain ⟨R, hdecomp, _, _, _, hR_zero2⟩ := exists_redeiPoly_decomposition f
  set S : Finset F := Finset.univ.filter (fun c : F ↦ 0 < lineIntersectionCount f d₀ c)
  have hS_card : S.card = q / s := by
    have hconst : ∀ c ∈ S, lineIntersectionCount f d₀ c = s := by
      intro c hc
      have hpos : 0 < lineIntersectionCount f d₀ c := (Finset.mem_filter.mp hc).2
      rw [lineIntersectionCount_def] at hpos
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      have hcx : c = f x - d₀ * x := (Set.mem_ofPred_eq.mp hx).symm
      rw [hcx, ← hkd₀]
      simpa using uniform_lineIntersectionCount_of_one_lt_pow he he1 d₀ x 0
    have hsum : ∑ c ∈ S, lineIntersectionCount f d₀ c = q := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · exact sum_lineIntersectionCount f d₀
      · intro c _ hc
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
        exact hc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    rw [← hsum, Nat.mul_div_cancel _ hs_pos]
  set r₀ := evalY d₀ R
  set m₀ := (nonDirectionPoly f).eval d₀
  have hm₀ : m₀ ≠ 0 := eval_nonDirectionPoly_ne_zero hd₀
  have hg_eq : evalY d₀ (redeiPoly f) = Polynomial.X ^ q - Polynomial.X + Polynomial.C m₀ * r₀ := by
    have h1 := congrArg (evalY d₀) hdecomp
    rw [map_add, map_sub, map_mul, map_pow, evalY_X, evalY_C] at h1; exact h1
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, add_zero] at hg_eq
    exact (notMem_directionSet_iff_evalY_redeiPoly f d₀).mpr hg_eq hd₀
  have hr₀_deg : r₀.natDegree ≤ N - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_evalY, hR_zero2 i (by omega) (by omega), Polynomial.eval_zero]
  have hr₀_roots : ∀ c ∈ S, r₀.eval c = 0 := by
    intro c hc
    have hpos : 0 < lineIntersectionCount f d₀ c := (Finset.mem_filter.mp hc).2
    have hg0 : (evalY d₀ (redeiPoly f)).eval c = 0 := by
      have hrm : (evalY d₀ (redeiPoly f)).rootMultiplicity c = lineIntersectionCount f d₀ c :=
        rootMultiplicity_evalY_redeiPoly f d₀ c
      have hdvd1 : (Polynomial.X - Polynomial.C c) ^ 1 ∣ evalY d₀ (redeiPoly f) :=
        dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ (evalY d₀ (redeiPoly f)).rootMultiplicity c))
          (Polynomial.pow_rootMultiplicity_dvd _ c)
      rw [pow_one, Polynomial.dvd_iff_isRoot] at hdvd1
      exact hdvd1
    have hXq0 : (Polynomial.X ^ q - Polynomial.X : Polynomial F).eval c = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        show q = Fintype.card F from Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
    have hev := congrArg (Polynomial.eval c) hg_eq
    rw [hg0, Polynomial.eval_add, hXq0, zero_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hm₀
  have hle_roots : S.card ≤ r₀.roots.card := by
    have hsub : S.val ⊆ r₀.roots := fun c hc ↦ (Polynomial.mem_roots hr₀_ne).mpr (hr₀_roots c hc)
    exact Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hcard_le : r₀.roots.card ≤ r₀.natDegree := Polynomial.card_roots' _
  omega

/-- The lower-degree part of the root polynomial satisfies an equation with constant quotient. -/
private theorem root_poly_recurrence {e : ℕ} {f : F → F}
    (he : HasLineMultiplicityDvd (ringChar F ^ e) f) (he1 : 1 ≤ e)
    (hs2 : 2 < ringChar F ^ e) (hlt : ringChar F ^ e < Nat.card F) {d : F}
    (u : Polynomial F) (R : (Polynomial F)[X])
    (hR_zero2 : ∀ i : ℕ, 2 ≤ i → (directionSet f).ncard ≤ i → R.coeff i = 0)
    (hg_eq : u ^ (ringChar F ^ e) = Polynomial.X ^ Nat.card F - Polynomial.X +
      Polynomial.C ((nonDirectionPoly f).eval d) * evalY d R)
    (hu_monic : u.Monic) (hu_deg : u.natDegree = Nat.card F / ringChar F ^ e)
    (hu_dvd_Xq : u ∣ Polynomial.X ^ Nat.card F - Polynomial.X) :
    let s := ringChar F ^ e
    let q := Nat.card F
    let w := u - Polynomial.X ^ (q / s)
    2 ≤ q / s ∧ w.natDegree < q / s ∧
      ∃ c₀ : F, c₀ ≠ 0 ∧
        Polynomial.X + w ^ s = Polynomial.C c₀ * (Polynomial.X ^ (q / s) + w) := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F
  set s := p ^ e
  set q := Nat.card F
  set N := (directionSet f).ncard
  set r₀ := evalY d R
  set m₀ := (nonDirectionPoly f).eval d
  have hp : p.Prime := CharP.char_is_prime F p
  have hs_pos : 0 < s := pow_pos hp.pos e
  have hsdvdq : s ∣ q := hasLineMultiplicityDvd_dvd_natCard he
  set m := (N - 1) / s
  have hN_upper : (s - 1) * N ≤ q - 1 := upper_bound_of_one_lt_pow he (by omega)
  have hm_bound : (s - 1) * (s * m) ≤ q - s := by
    have hsm : s * m ≤ N - 1 := Nat.mul_div_le (N - 1) s
    have h1 : (s - 1) * (s * m) ≤ (s - 1) * (N - 1) := Nat.mul_le_mul_left (s - 1) hsm
    have hN1 : 1 ≤ N :=
      ((Set.ncard_pos (Set.toFinite _)).mpr (directionSet_nonempty f)).nat_succ_le
    have h2 : (s - 1) * (N - 1) + (s - 1) = (s - 1) * N := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hN1]
    omega
  have hqs_ge2 : 2 ≤ q / s := by
    rcases hsdvdq with ⟨t, hqt⟩
    rw [hqt, Nat.mul_div_cancel_left _ hs_pos]
    by_contra hlt2
    have ht1 : t ≤ 1 := by omega
    have h1 : q ≤ s := by
      rw [hqt]; exact (Nat.mul_le_mul_left s ht1).trans (by simp)
    omega
  have hm_lt_qs : m < q / s := by
    rcases hsdvdq with ⟨t, hqt⟩
    rw [hqt, Nat.mul_div_cancel_left _ hs_pos]
    have h1 : (s - 1) * (s * m) ≤ s * t - s := by simpa [hqt] using hm_bound
    have ht_pos : 0 < t := by
      rw [hqt, Nat.mul_div_cancel_left _ hs_pos] at hqs_ge2
      omega
    have hts : s * t - s = s * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hts] at h1
    have hle1 : (s - 1) * m ≤ t - 1 :=
      Nat.le_of_mul_le_mul_left (by rwa [mul_left_comm s (s - 1) m]) hs_pos
    have h2m : 2 * m ≤ (s - 1) * m := Nat.mul_le_mul_right m (by omega)
    omega
  set w : Polynomial F := u - Polynomial.X ^ (q / s)
  have hw_deg : w.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hkq : k = q / s
    · subst hkq
      have hlead : u.coeff (q / s) = 1 := by rw [← hu_deg]; exact hu_monic.leadingCoeff
      simp [hlead]
    · by_cases hgt : q / s < k
      · have hu0' : u.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hu_deg.symm ▸ hgt)
        simp [hu0', hkq]
      · have hk_lt : k < q / s := lt_of_le_of_ne (not_lt.mp hgt) hkq
        have hk_pos : 0 < k := (Nat.zero_le m).trans_lt hk
        have hsk_ge2 : 2 ≤ s * k := calc
          2 ≤ s := by omega
          _ = s * 1 := (mul_one s).symm
          _ ≤ s * k := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hk_pos)
        have hsk_geN : N ≤ s * k := by
          have hk1 : m + 1 ≤ k := by omega
          have hsm : N - 1 < s * (m + 1) := Nat.lt_mul_div_succ (N - 1) hs_pos
          have hmul : s * (m + 1) ≤ s * k := Nat.mul_le_mul_left s hk1
          omega
        have hr₀0 : r₀.coeff (s * k) = 0 := by
          rw [coeff_evalY, hR_zero2 (s * k) hsk_ge2 hsk_geN, Polynomial.eval_zero]
        have hus : (u ^ s).coeff (s * k) = (u.coeff k) ^ s := by
          have : Fact p.Prime := ⟨hp⟩
          rw [← Polynomial.map_iterateFrobenius_expand p u e, Polynomial.coeff_map,
            Polynomial.coeff_expand hs_pos, ite_eq_left ⟨k, rfl⟩,
            Nat.mul_div_cancel_left k hs_pos]
          rfl
        have hsk_lt_q : s * k < q := by
          rcases hsdvdq with ⟨t, hqt⟩
          rw [hqt, Nat.mul_div_cancel_left _ hs_pos] at hk_lt
          rw [hqt]
          exact Nat.mul_lt_mul_of_pos_left hk_lt hs_pos
        have hg_coeff := congrArg (fun P : Polynomial F ↦ P.coeff (s * k)) hg_eq
        rw [hus, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C_mul, hr₀0, mul_zero, add_zero,
          ite_eq_right (Nat.ne_of_lt hsk_lt_q), ite_eq_right (show (1 : ℕ) ≠ s * k by omega),
          sub_self] at hg_coeff
        have huk0 : u.coeff k = 0 := eq_zero_of_pow_eq_zero hg_coeff
        simp [huk0, hkq]
  have hus_eq : u ^ s = Polynomial.X ^ q + w ^ s := by
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (Polynomial F) p := Polynomial.charP
    have hu_eq : u = Polynomial.X ^ (q / s) + w := by simp [w]
    rw [hu_eq, add_pow_char_pow (R := Polynomial F) _ _ p e, ← pow_mul, Nat.div_mul_cancel hsdvdq]
  have hu_dvd_X_add_ws : u ∣ (Polynomial.X + w ^ s : Polynomial F) := by
    have hdiff : Polynomial.X + w ^ s = u ^ s - (Polynomial.X ^ q - Polynomial.X) := by
      linear_combination -hus_eq
    rw [hdiff]
    exact dvd_sub (dvd_pow_self u (Nat.ne_of_gt hs_pos)) hu_dvd_Xq
  obtain ⟨Q, hQ⟩ := hu_dvd_X_add_ws
  have hderiv_ws : Polynomial.derivative (w ^ s) = 0 := by
    rw [Polynomial.derivative_pow]
    have hs0 : (s : F) = 0 :=
      (CharP.cast_eq_zero_iff F p s).mpr (dvd_pow_self p (Nat.ne_of_gt he1))
    simp [hs0]
  have hp_dvd_qs : p ∣ q / s := by
    obtain ⟨h, _, hcard⟩ := FiniteField.card F p
    have hqh : q = p ^ (h : ℕ) := by
      change Nat.card F = _; rw [Nat.card_eq_fintype_card]; exact hcard
    have heh : e < (h : ℕ) := by
      by_contra hge
      have h1 : q ≤ s := by rw [hqh]; exact pow_le_pow_right₀ hp.one_le (not_lt.mp hge)
      omega
    rcases hsdvdq with ⟨t, hqt⟩
    rw [hqt, Nat.mul_div_cancel_left _ hs_pos]
    have hp_pow : p ^ (e + 1) ∣ p ^ (h : ℕ) := pow_dvd_pow p (by omega)
    rw [← hqh, hqt, pow_succ] at hp_pow
    exact (Nat.mul_dvd_mul_iff_left hs_pos).mp hp_pow
  have hderiv_u : Polynomial.derivative u = Polynomial.derivative w := by
    have hu_eq : u = Polynomial.X ^ (q / s) + w := by simp [w]
    rw [hu_eq, map_add, Polynomial.derivative_X_pow]
    have hqs0 : ((q / s : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (q / s)).mpr hp_dvd_qs
    simp [hqs0]
  have hQ_deriv : Polynomial.derivative Q = 0 := by
    have hd := congrArg Polynomial.derivative hQ
    rw [map_add, Polynomial.derivative_X, hderiv_ws, add_zero, Polynomial.derivative_mul,
      hderiv_u] at hd
    have hrel : u * Polynomial.derivative Q = 1 - Polynomial.derivative w * Q := by
      linear_combination -hd
    by_contra hQd0
    have hQ_deg : Q.natDegree ≤ s * m - q / s := by
      have hXws_ne : Polynomial.X + w ^ s ≠ 0 := fun h0 ↦ by
        have h1 := congrArg Polynomial.derivative h0
        rw [map_add, Polynomial.derivative_X, hderiv_ws, add_zero, Polynomial.derivative_zero]
          at h1
        exact one_ne_zero h1
      have hXws_deg : (Polynomial.X + w ^ s : Polynomial F).natDegree ≤ max 1 (s * m) := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact le_max_of_le_right
          ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left s hw_deg))
      have hdeg_add : u.natDegree + Q.natDegree = (Polynomial.X + w ^ s).natDegree := by
        have hQne : Q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hQ; exact hXws_ne hQ
        rw [← Polynomial.natDegree_mul hu_monic.ne_zero hQne, ← hQ]
      rw [hu_deg] at hdeg_add; omega
    have hrhs_deg : (1 - Polynomial.derivative w * Q : Polynomial F).natDegree < u.natDegree := by
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · simp only [Polynomial.natDegree_one, hu_deg]; omega
      · refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hwd_deg : (Polynomial.derivative w).natDegree ≤ m - 1 :=
          (Polynomial.natDegree_derivative_le w).trans (by omega)
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hw0' : w.natDegree = 0 := by omega
          have hwd0 : Polynomial.derivative w = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hw0', Polynomial.derivative_C]
          have hd1 := congrArg Polynomial.derivative hQ
          rw [map_add, Polynomial.derivative_X, hderiv_ws, add_zero, Polynomial.derivative_mul,
            hderiv_u, hwd0, zero_mul, zero_add] at hd1
          have hdeg0 := Polynomial.natDegree_mul hu_monic.ne_zero hQd0
          rw [← hd1, Polynomial.natDegree_one, hu_deg] at hdeg0
          omega
        have hnum : s * m + m < 2 * (q / s) := by
          have h1 : (s - 1) * s * ((s + 1) * m) ≤ (s + 1) * (q - s) := by
            calc (s - 1) * s * ((s + 1) * m)
                = (s + 1) * ((s - 1) * (s * m)) := by ring
              _ ≤ (s + 1) * (q - s) := Nat.mul_le_mul_left (s + 1) hm_bound
          have h2 : (s + 1) * (q - s) < (s + 1) * q :=
            Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) hs_pos) (by omega)
          have h3 : (s + 1) * q ≤ (2 * (s - 1)) * q :=
            Nat.mul_le_mul_right q (by omega)
          have h4 : (2 * (s - 1)) * q = (s - 1) * s * (2 * (q / s)) := by
            calc (2 * (s - 1)) * q
                = (s - 1) * (2 * (s * (q / s))) := by rw [Nat.mul_div_cancel' hsdvdq]; ring
              _ = (s - 1) * s * (2 * (q / s)) := by ring
          have h5 : (s + 1) * m < 2 * (q / s) :=
            Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (h4 ▸ h3)))
          linarith
        rw [hu_deg]; omega
    have hdeg_eq := Polynomial.natDegree_mul hu_monic.ne_zero hQd0
    rw [hrel] at hdeg_eq
    omega
  have hunit : Polynomial.derivative w * Q = 1 := by
    have hd := congrArg Polynomial.derivative hQ
    rw [map_add, Polynomial.derivative_X, hderiv_ws, add_zero, Polynomial.derivative_mul,
      hderiv_u, hQ_deriv, mul_zero, add_zero] at hd
    exact hd.symm
  have hQ_deg0 : Q.natDegree = 0 := by
    have hsum :
        (Polynomial.derivative w).natDegree + Q.natDegree = (1 : Polynomial F).natDegree := by
      rw [← Polynomial.natDegree_mul (left_ne_zero_of_mul_eq_one hunit)
        (right_ne_zero_of_mul_eq_one hunit), hunit]
    rw [Polynomial.natDegree_one] at hsum; omega
  set c₀ := Q.coeff 0
  have hQc₀ : Q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    rw [hQc₀, h0, map_zero, mul_zero] at hunit; exact zero_ne_one hunit
  have hrec : Polynomial.X + w ^ s = Polynomial.C c₀ * (Polynomial.X ^ (q / s) + w) := by
    rw [hQ, hQc₀, mul_comm]; congr 1; simp [w]
  exact ⟨hqs_ge2, hw_deg.trans_lt hm_lt_qs, c₀, hc₀_ne, hrec⟩

/-- **Ball (2003) linearized projection lemma**: let `2 < s = p ^ e < q = Nat.card F` with
`IsMaxDirectionPrimePow e f`, and let `d ∈ directionSet f` satisfy
`lineIntersectionCount f d 0 = s` (with `f 0 = 0`). Then:
1. there exists a subfield `K : Subfield F` of cardinality `s`, and
2. there exists an `F`-polynomial `u : Polynomial F` of degree `q / s` that is `K`-linear on `F`
   and vanishes at `c : F` iff `∃ x : F, f x - d * x = c`. -/
theorem exists_linearized_image_poly {e : ℕ} {f : F → F}
    (hmax : IsMaxDirectionPrimePow e f) (hs2 : 2 < ringChar F ^ e)
    (hlt : ringChar F ^ e < Nat.card F) (hf0 : f 0 = 0) {d : F}
    (hkd : lineIntersectionCount f d 0 = ringChar F ^ e) :
    (∃ K : Subfield F, Nat.card K = ringChar F ^ e) ∧
      ∃ u : Polynomial F, u.natDegree = Nat.card F / ringChar F ^ e ∧
        (∀ a b : F, u.eval (a + b) = u.eval a + u.eval b) ∧
        (∀ c : F, c ^ (ringChar F ^ e) = c → ∀ x : F, u.eval (c * x) = c * u.eval x) ∧
        (∀ c : F, u.eval c = 0 ↔ ∃ x : F, f x - d * x = c) := by
  classical
  let _ := Fintype.ofFinite F
  set p := ringChar F; set s := p ^ e; set q := Nat.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [s, h0] at hs2
  have hs_pos : 0 < s := pow_pos hp.pos e
  have hsdvdq : s ∣ q := hasLineMultiplicityDvd_dvd_natCard (isMaxDirectionPrimePow_iff.mp hmax).1
  have he : HasLineMultiplicityDvd s f := (isMaxDirectionPrimePow_iff.mp hmax).1
  set S : Finset F := Finset.univ.filter (fun c : F ↦ 0 < lineIntersectionCount f d c)
  set u : Polynomial F := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hconst : ∀ c ∈ S, lineIntersectionCount f d c = s := by
    intro c hc
    have hpos : 0 < lineIntersectionCount f d c := (Finset.mem_filter.mp hc).2
    rw [lineIntersectionCount_def] at hpos
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hcx : c = f x - d * x := (Set.mem_ofPred_eq.mp hx).symm
    rw [hcx, ← hkd, ← show f 0 - d * 0 = 0 by simp [hf0]]
    exact uniform_lineIntersectionCount_of_one_lt_pow he he1 d x 0
  have hS_card : S.card = q / s := by
    have hsum : ∑ c ∈ S, lineIntersectionCount f d c = q := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · exact sum_lineIntersectionCount f d
      · intro c _ hc
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
        exact hc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    rw [← hsum, Nat.mul_div_cancel _ hs_pos]
  have hu_monic : u.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c
  have hu_deg : u.natDegree = q / s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c]
    simp [hS_card]
  have hu_pow : u ^ s = evalY d (redeiPoly f) := by
    rw [evalY_redeiPoly_eq_prod_pow, ← Finset.prod_pow]
    symm
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [hconst c hc]
    · intro c _ hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      rw [hc, pow_zero]
  have hu_eval : ∀ c : F, u.eval c = 0 ↔ ∃ x : F, f x - d * x = c := by
    intro c
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    constructor
    · rintro ⟨c', hc', rfl⟩
      rw [lineIntersectionCount_def] at hc'
      exact (Set.ncard_pos (Set.toFinite _)).mp hc'
    · rintro ⟨x, rfl⟩
      refine ⟨f x - d * x, ?_, rfl⟩
      rw [lineIntersectionCount_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, rfl⟩
  have hu0 : u.eval 0 = 0 := (hu_eval 0).mpr ⟨0, by simp [hf0]⟩
  obtain ⟨R, hdecomp, _, _, _, hR_zero2⟩ := exists_redeiPoly_decomposition f
  set r₀ := evalY d R
  set m₀ := (nonDirectionPoly f).eval d
  have hg_eq : u ^ s = Polynomial.X ^ q - Polynomial.X + Polynomial.C m₀ * r₀ := by
    rw [hu_pow]
    have h1 := congrArg (evalY d) hdecomp
    rwa [map_add, map_sub, map_mul, map_pow, evalY_X, evalY_C] at h1
  have hu_dvd_Xq : u ∣ (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
    rw [← prod_X_sub_C_eq_X_pow_natCard_sub_X]
    exact Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)
  set w : Polynomial F := u - Polynomial.X ^ (q / s)
  obtain ⟨hqs_ge2, hw_deg_lt, c₀, hc₀_ne, hrec⟩ :=
    root_poly_recurrence he he1 hs2 hlt u R hR_zero2 hg_eq hu_monic hu_deg hu_dvd_Xq
  change 2 ≤ q / s at hqs_ge2
  change w.natDegree < q / s at hw_deg_lt
  change Polynomial.X + w ^ s = Polynomial.C c₀ * (Polynomial.X ^ (q / s) + w) at hrec
  have hw0 : w.coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero_eq_eval_zero, hu0,
      ite_eq_right (by omega : (0 : ℕ) ≠ q / s), sub_zero]
  have hw_coeff_eq : ∀ k : ℕ,
      c₀ * w.coeff k = (if k = 1 then 1 else 0) +
        (if s ∣ k then (w.coeff (k / s)) ^ s else 0) -
        (if k = q / s then c₀ else 0) := by
    intro k
    have hc := congrArg (fun P : Polynomial F ↦ P.coeff k) hrec
    have hws_coeff : (w ^ s).coeff k = if s ∣ k then (w.coeff (k / s)) ^ s else 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← Polynomial.map_iterateFrobenius_expand p w e, Polynomial.coeff_map,
        Polynomial.coeff_expand hs_pos]
      split_ifs
      · rfl
      · exact map_zero _
    rw [Polynomial.coeff_add, Polynomial.coeff_X, hws_coeff, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    by_cases hk1 : k = 1
    · subst hk1
      have hne : (1 : ℕ) ≠ q / s := by omega
      simp only [↓reduceIte, hne, mul_zero, zero_add, sub_zero] at hc ⊢
      linear_combination -hc
    · have hk1' : (1 : ℕ) ≠ k := Ne.symm hk1
      by_cases hkq : k = q / s
      · subst hkq
        simp only [hk1, hk1', ↓reduceIte, mul_one, zero_add] at hc ⊢
        linear_combination -hc
      · simp only [hk1, hk1', hkq, ↓reduceIte, mul_zero, zero_add, sub_zero] at hc ⊢
        linear_combination -hc
  have hw_supp : ∀ k : ℕ, k < q / s → w.coeff k ≠ 0 → ∃ a : ℕ, k = s ^ a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk_lt hwk
      by_cases hk0 : k = 0
      · subst hk0; exact absurd hw0 hwk
      · by_cases hk1 : k = 1
        · exact ⟨0, by simp [hk1]⟩
        · have hk_ne_qs : k ≠ q / s := Nat.ne_of_lt hk_lt
          have heq := hw_coeff_eq k
          rw [ite_eq_right hk1, ite_eq_right hk_ne_qs, zero_add, sub_zero] at heq
          by_cases hdvd : s ∣ k
          · rw [ite_eq_left hdvd] at heq
            have hk_div_lt : k / s < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by omega)
            have hwk_div : w.coeff (k / s) ≠ 0 := fun h0 ↦ by
              rw [h0, zero_pow (Nat.ne_of_gt hs_pos)] at heq
              exact hwk ((mul_eq_zero.mp heq).resolve_left hc₀_ne)
            obtain ⟨a, ha⟩ := ih (k / s) hk_div_lt (hk_div_lt.trans hk_lt) hwk_div
            refine ⟨a + 1, ?_⟩
            rw [pow_succ', ← ha, Nat.mul_div_cancel' hdvd]
          · rw [ite_eq_right hdvd] at heq
            exact absurd ((mul_eq_zero.mp heq).resolve_left hc₀_ne) hwk
  have hqs_pow : ∃ b : ℕ, q / s = s ^ b := by
    have heq := hw_coeff_eq (q / s)
    have hwqs0 : w.coeff (q / s) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hw_deg_lt
    have hqs_ne1 : q / s ≠ 1 := by omega
    rw [hwqs0, mul_zero, ite_eq_right hqs_ne1, ite_eq_left rfl, zero_add] at heq
    have hdvd_qs : s ∣ q / s := by
      by_contra hndvd
      rw [ite_eq_right hndvd, zero_sub] at heq
      exact hc₀_ne (neg_eq_zero.mp heq.symm)
    rw [ite_eq_left hdvd_qs] at heq
    have hne_div : w.coeff ((q / s) / s) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Nat.ne_of_gt hs_pos), zero_sub] at heq
      exact hc₀_ne (neg_eq_zero.mp heq.symm)
    have hdiv_lt : (q / s) / s < q / s := Nat.div_lt_self (by omega) (by omega)
    obtain ⟨a, ha⟩ := hw_supp ((q / s) / s) hdiv_lt hne_div
    refine ⟨a + 1, ?_⟩
    rw [pow_succ', ← ha, Nat.mul_div_cancel' hdvd_qs]
  obtain ⟨b, hb⟩ := hqs_pow
  have hq_eq_s : q = s ^ (b + 1) := by
    rw [← Nat.mul_div_cancel' hsdvdq, hb, pow_succ']
  obtain ⟨h, _, hcard⟩ := FiniteField.card F p
  have hqh : q = p ^ (h : ℕ) := by
    change Nat.card F = _; rw [Nat.card_eq_fintype_card]; exact hcard
  have he_dvd_h : e ∣ (h : ℕ) := by
    have hpe : p ^ (h : ℕ) = p ^ (e * (b + 1)) := by
      rw [← hqh, hq_eq_s, show s = p ^ e from rfl, ← pow_mul]
    have heq := (Nat.pow_right_injective hp.two_le) hpe
    exact ⟨b + 1, heq⟩
  have hK : ∃ K : Subfield F, Nat.card K = s :=
    ⟨MPY2612Sec1.subfieldOfPow F e, MPY2612Sec1.natCard_subfieldOfPow he1 hqh he_dvd_h⟩
  have hu_supp : ∀ k : ℕ, u.coeff k ≠ 0 → ∃ a : ℕ, k = s ^ a := by
    intro k huk
    by_cases hkq : k = q / s
    · subst hkq; exact ⟨b, hb⟩
    · by_cases hgt : q / s < k
      · exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt (hu_deg.symm ▸ hgt)) huk
      · have hk_lt : k < q / s := lt_of_le_of_ne (not_lt.mp hgt) hkq
        have hwk : w.coeff k = u.coeff k := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hkq, sub_zero]
        exact hw_supp k hk_lt (hwk ▸ huk)
  have hu_add : ∀ x y : F, u.eval (x + y) = u.eval x + u.eval y := by
    have hterm : ∀ k : ℕ, ∀ x y : F,
        (u.coeff k * (x + y) ^ k) = u.coeff k * x ^ k + u.coeff k * y ^ k := by
      intro k x y
      by_cases huk : u.coeff k = 0
      · simp [huk]
      · obtain ⟨a, rfl⟩ := hu_supp k huk
        have : Fact p.Prime := ⟨hp⟩
        have hpow : (x + y) ^ (s ^ a) = x ^ (s ^ a) + y ^ (s ^ a) := by
          rw [show s ^ a = p ^ (e * a) by rw [← pow_mul], add_pow_char_pow]
        rw [hpow, mul_add]
    intro x y
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp_rw [hterm, Finset.sum_add_distrib]
  have hu_smul : ∀ c : F, c ^ s = c → ∀ x : F, u.eval (c * x) = c * u.eval x := by
    intro c hc x
    have hcpow : ∀ a : ℕ, c ^ (s ^ a) = c := fun a ↦ by
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ, pow_mul, ih, hc]
    have hterm : ∀ k : ℕ, u.coeff k * (c * x) ^ k = c * (u.coeff k * x ^ k) := by
      intro k
      by_cases huk : u.coeff k = 0
      · simp [huk]
      · obtain ⟨a, rfl⟩ := hu_supp k huk
        rw [mul_pow, hcpow a]; ring
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  exact ⟨hK, u, hu_deg, hu_add, hu_smul, hu_eval⟩

end Linearized

end FiniteField
