/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.NumberTheory.Niven
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The minimal polynomial of `2 cos (2π / n)`

Adapted and generalized from GrothendieckArchivesProofs.

For `n ≥ 3` let `Ψₙ` be the minimal polynomial over `ℤ` of `2 cos (2π / n)`. Lehmer's theorem
identifies it through the cyclotomic polynomial: `Ψₙ` is monic of degree `φ(n) / 2`, and
`X ^ (φ(n) / 2) Ψₙ(X + X⁻¹) = Φₙ(X)`. Since this identity holds over `ℤ`, it specialises to every
field. A root of `Ψₙ` in a field is of the form `ζ + ζ⁻¹` in its algebraic closure, where `ζ`
is a root of `Φₙ`. Modulo an odd prime `p` this gives `Ψₚ ≡ (X − 2) ^ ((p − 1) / 2)` and
`Ψ₂ₚ ≡ (X + 2) ^ ((p − 1) / 2)`.

## Main definitions

* `Polynomial.compAddInv P`: the polynomial `X ^ (deg P) P(X + X⁻¹)`.

## Main statements

* `Polynomial.compAddInv_minpoly_two_mul_cos`: `X ^ d Ψₙ(X + X⁻¹) = Φₙ`, `d = deg Ψₙ`.
* `Polynomial.two_mul_natDegree_minpoly_two_mul_cos`: `2 deg Ψₙ = φ(n)`.
* `Polynomial.isRoot_cyclotomic_of_aeval_minpoly_two_mul_cos`: in any field, if `ζ ≠ 0` and
  `Ψₙ(ζ + ζ⁻¹) = 0`, then `Φₙ(ζ) = 0`.
* `Polynomial.map_minpoly_two_mul_cos_prime` and `Polynomial.map_minpoly_two_mul_cos_two_mul_prime`:
  the reductions of `Ψₚ` and `Ψ₂ₚ` modulo an odd prime `p`.

## References

* D. H. Lehmer, *A note on trigonometric algebraic numbers*, Amer. Math. Monthly 40 (1933),
  165–166, doi:10.2307/2301023. The identity is restated as Eq. (1) in
  [Tangsupphathawat, Komatsu and Laohakosol (2018)](
  https://cs.uwaterloo.ca/journals/JIS/VOL21/Laohakosol/lao8.pdf#page=2).
* For the Chebyshev approach, see W. Watkins and J. Zeitlin,
  *The minimal polynomial of cos(2π/n)*, Amer. Math. Monthly 100 (1993), 471–474,
  doi:10.2307/2324301.
-/

public section

namespace Polynomial

open Finset

section CompAddInv

variable {S : Type*} [CommSemiring S]

/-- The polynomial `X ^ (deg P) P(X + X⁻¹)`. -/
noncomputable def compAddInv (P : S[X]) : S[X] :=
  ∑ i ∈ range (P.natDegree + 1), C (P.coeff i) * X ^ (P.natDegree - i) * (X ^ 2 + 1) ^ i

theorem aeval_compAddInv {L : Type*} [Field L] [Algebra S L] (P : S[X]) {z : L} (hz : z ≠ 0) :
    aeval z (compAddInv P) = z ^ P.natDegree * aeval (z + z⁻¹) P := by
  rw [compAddInv, map_sum, aeval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ P.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp
  rw [map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X, map_add, map_pow, aeval_X, map_one,
    this, mul_pow, Algebra.smul_def, ← Nat.sub_add_cancel hi, pow_add, Nat.add_sub_cancel]
  ring

theorem eval_zero_compAddInv (P : S[X]) : (compAddInv P).eval 0 = P.leadingCoeff := by
  rw [compAddInv, eval_finsetSum, sum_range_succ, sum_eq_zero fun i hi => ?_]
  · rw [leadingCoeff]; simp
  · simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hi))]

private theorem natDegree_summand_le (P : S[X]) (i : ℕ) (hi : i ≤ P.natDegree) :
    (C (P.coeff i) * X ^ (P.natDegree - i) * (X ^ 2 + 1 : S[X]) ^ i).natDegree ≤
      P.natDegree + i := by
  refine natDegree_mul_le.trans ?_
  have h1 := (natDegree_C_mul_le (P.coeff i) (X ^ (P.natDegree - i) : S[X])).trans
    (natDegree_X_pow_le _)
  have h2 : ((X ^ 2 + 1 : S[X]) ^ i).natDegree ≤ 2 * i :=
    (natDegree_pow_le_of_le i (by compute_degree)).trans_eq (mul_comm _ _)
  omega

theorem natDegree_compAddInv_le (P : S[X]) : (compAddInv P).natDegree ≤ 2 * P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_summand_le P i (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans
      (by have := Nat.lt_succ_iff.1 (mem_range.1 hi); omega)

theorem coeff_compAddInv_two_mul (P : S[X]) :
    (compAddInv P).coeff (2 * P.natDegree) = P.leadingCoeff := by
  have hq : ((X ^ 2 + 1 : S[X]) ^ P.natDegree).coeff (2 * P.natDegree) = 1 := by
    nontriviality S
    have hm : (X ^ 2 + 1 : S[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
    have hd : ((X ^ 2 + 1 : S[X]) ^ P.natDegree).natDegree = 2 * P.natDegree := by
      rw [hm.natDegree_pow, show (X ^ 2 + 1 : S[X]) = X ^ 2 + C 1 by simp,
        natDegree_X_pow_add_C, mul_comm]
    rw [← hd]; exact (hm.pow _).coeff_natDegree
  rw [compAddInv, finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add]
  · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, hq, mul_one, leadingCoeff]
  · intro i hi
    have hi := mem_range.1 hi
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_summand_le P i hi.le).trans_lt (by omega))

theorem natDegree_compAddInv [Nontrivial S] {P : S[X]} (hP : P.Monic) :
    (compAddInv P).natDegree = 2 * P.natDegree :=
  le_antisymm (natDegree_compAddInv_le P) (le_natDegree_of_ne_zero (by
    rw [coeff_compAddInv_two_mul, hP.leadingCoeff]; exact one_ne_zero))

end CompAddInv

open Complex IntermediateField in
/-- **Lehmer's theorem.** For `n ≥ 3`, the minimal polynomial `Ψₙ` of `2 cos (2π / n)` over `ℤ`
satisfies `X ^ (deg Ψₙ) Ψₙ(X + X⁻¹) = Φₙ(X)`. -/
theorem compAddInv_minpoly_two_mul_cos {n : ℕ} (hn : 3 ≤ n) :
    compAddInv (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = cyclotomic n ℤ := by
  have hpos : 0 < n := by omega
  set x : ℝ := 2 * Real.pi / n
  set ζ : ℂ := exp (x * I)
  have hζ : IsPrimitiveRoot ζ n := by
    convert isPrimitiveRoot_exp n hpos.ne' using 2; simp only [x]; push_cast; ring
  have hc : ((2 * Real.cos x : ℝ) : ℂ) = ζ + ζ⁻¹ := by
    rw [show ζ⁻¹ = cos x - sin x * I by rw [cos_sub_sin_I, neg_mul, exp_neg],
      show ζ = cos x + sin x * I from (cos_add_sin_I _).symm]
    push_cast; ring
  have hint : IsIntegral ℤ (ζ + ζ⁻¹) := (hζ.isIntegral hpos).add (hζ.inv.isIntegral hpos)
  have hΨ : minpoly ℤ (2 * Real.cos x) = minpoly ℤ (ζ + ζ⁻¹) := by
    rw [← hc]; exact (minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective _).symm
  rw [hΨ]
  set Ψ := minpoly ℤ (ζ + ζ⁻¹)
  have hmon : Ψ.Monic := minpoly.monic hint
  -- `2 deg Ψ ≤ φ(n)`: `ℚ⟮ζ + ζ⁻¹⟯` is real, so `ℚ⟮ζ⟯` has degree at least `2` over it.
  have hdeg : 2 * Ψ.natDegree ≤ n.totient := by
    have hA : Module.finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ = Ψ.natDegree := by
      rw [adjoin.finrank hint.tower_top, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
        hmon.natDegree_map]
    have hB : Module.finrank ℚ ℚ⟮ζ⟯ = n.totient := by
      rw [adjoin.finrank (hζ.isIntegral hpos).tower_top, ← cyclotomic_eq_minpoly_rat hζ hpos,
        natDegree_cyclotomic]
    have hle : ℚ⟮ζ + ζ⁻¹⟯ ≤ ℚ⟮ζ⟯ := adjoin_simple_le_iff.2
      (add_mem (mem_adjoin_simple_self ℚ ζ) (inv_mem (mem_adjoin_simple_self ℚ ζ)))
    have hmul := finrank_bot_mul_relfinrank hle
    have hne : relfinrank ℚ⟮ζ + ζ⁻¹⟯ ℚ⟮ζ⟯ ≠ 1 := fun h => by
      have hR : ℚ⟮ζ + ζ⁻¹⟯ ≤ (ofRealAm.restrictScalars ℚ).fieldRange :=
        adjoin_simple_le_iff.2 ⟨2 * Real.cos x, hc⟩
      obtain ⟨r, hr⟩ := hR (relfinrank_eq_one_iff.1 h (mem_adjoin_simple_self ℚ ζ))
      have him := congrArg im (show (r : ℂ) = ζ from hr)
      rw [ofReal_im, exp_ofReal_mul_I_im] at him
      have h3 := mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (3 : ℝ) ≤ n) Real.pi_pos.le
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_pos])).ne him
    have h0 : relfinrank ℚ⟮ζ + ζ⁻¹⟯ ℚ⟮ζ⟯ ≠ 0 := fun h => by
      rw [h, mul_zero, hB] at hmul; exact (Nat.totient_pos.2 hpos).ne hmul
    rw [hA, hB] at hmul
    rw [← hmul, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hroot : aeval ζ (compAddInv Ψ) = 0 := by
    rw [aeval_compAddInv _ (exp_ne_zero _), minpoly.aeval, mul_zero]
  have hdvd : cyclotomic n ℤ ∣ compAddInv Ψ := by
    rw [cyclotomic_eq_minpoly hζ hpos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) hroot
  have hcomp : (compAddInv Ψ).Monic := by
    rw [Monic, leadingCoeff, natDegree_compAddInv hmon, coeff_compAddInv_two_mul, hmon.leadingCoeff]
  apply eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic n ℤ) hcomp hdvd
  rwa [natDegree_compAddInv hmon, natDegree_cyclotomic]

/-- `2 cos (2π / n)` is integral over `ℤ`, so its minimal polynomial is monic. -/
theorem monic_minpoly_two_mul_cos (n : ℕ) : (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).Monic :=
  minpoly.monic (by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      Real.isIntegral_two_mul_cos_rat_mul_pi (2 / n : ℚ))

/-- For `n ≥ 3`, the degree of `2 cos (2π / n)` over `ℚ` is `φ(n) / 2`. -/
theorem two_mul_natDegree_minpoly_two_mul_cos {n : ℕ} (hn : 3 ≤ n) :
    2 * (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).natDegree = n.totient := by
  rw [← natDegree_compAddInv (monic_minpoly_two_mul_cos n), compAddInv_minpoly_two_mul_cos hn,
    natDegree_cyclotomic]

/-- In any field, if `ζ ≠ 0` and `ζ + ζ⁻¹` is a root of the minimal polynomial `Ψₙ` of
`2 cos (2π / n)`, `n ≥ 3`, then `ζ` is a root of the cyclotomic polynomial `Φₙ`. -/
theorem isRoot_cyclotomic_of_aeval_minpoly_two_mul_cos {k : Type*} [Field k] {n : ℕ}
    (hn : 3 ≤ n) {ζ : k} (hζ : ζ ≠ 0)
    (h : aeval (ζ + ζ⁻¹) (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    IsRoot (cyclotomic n k) ζ := by
  have := aeval_compAddInv (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) hζ
  rw [h, mul_zero, compAddInv_minpoly_two_mul_cos hn, aeval_def, eval₂_eq_eval_map,
    map_cyclotomic] at this
  exact this

/-- In an algebraically closed field, every element is `ζ + ζ⁻¹` for some `ζ ≠ 0`. -/
theorem _root_.IsAlgClosed.exists_eq_add_inv {k : Type*} [Field k] [IsAlgClosed k] (α : k) :
    ∃ ζ : k, ζ ≠ 0 ∧ α = ζ + ζ⁻¹ := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (X ^ 2 - C α * X + 1 : k[X])
    (by rw [show (X ^ 2 - C α * X + 1 : k[X]).degree = 2 by compute_degree!]; simp)
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one] at hζ
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  exact ⟨ζ, hζ0, mul_left_cancel₀ hζ0 (by
    rw [mul_add, mul_inv_cancel₀ hζ0]; linear_combination -hζ)⟩

section Reduction

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two polynomials over `ZMod p` agree if `z ^ e P(z + z⁻¹) = z ^ e Q(z + z⁻¹)` for every
nonzero `z` of an algebraic closure. -/
private theorem eq_of_forall_aeval_add_inv {P Q : (ZMod p)[X]} (e : ℕ)
    (h : ∀ z : AlgebraicClosure (ZMod p), z ≠ 0 →
      z ^ e * aeval (z + z⁻¹) P = z ^ e * aeval (z + z⁻¹) Q) : P = Q := by
  apply map_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
    (algebraMap (ZMod p) _).injective
  refine Polynomial.funext fun w => ?_
  obtain ⟨z, hz, rfl⟩ := IsAlgClosed.exists_eq_add_inv w
  rw [eval_map_algebraMap, eval_map_algebraMap]
  exact mul_left_cancel₀ (pow_ne_zero e hz) (h z hz)

/-- If `Φₙ ≡ (X − s) ^ (2e)` with `s² = 1` and `deg Ψₙ = e`, then `Ψₙ ≡ (X − 2s) ^ e`. -/
private theorem map_minpoly_two_mul_cos_of_cyclotomic {n e : ℕ} (hn : 3 ≤ n) (s : ZMod p)
    (hs : s * s = 1) (hd : (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).natDegree = e)
    (hc : cyclotomic n (AlgebraicClosure (ZMod p)) =
      (X - C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s)) ^ (2 * e)) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom (ZMod p)) =
      (X - C (2 * s)) ^ e := by
  refine eq_of_forall_aeval_add_inv e fun z hz => ?_
  have hr := aeval_compAddInv (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) hz
  rw [compAddInv_minpoly_two_mul_cos hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic, hc,
    hd] at hr
  rw [show (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom (ZMod p)) =
      (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (algebraMap ℤ (ZMod p)) from rfl,
    aeval_map_algebraMap, ← hr]
  have hσ := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hs
  simp only [map_mul, map_one] at hσ
  simp only [eval_pow, eval_sub, eval_X, eval_C, map_pow, map_sub, aeval_X, aeval_C, map_mul,
    map_ofNat, pow_mul, ← mul_pow]
  congr 1
  field_simp
  linear_combination hσ

/-- Modulo an odd prime `p`, the minimal polynomial of `2 cos (2π / p)` reduces to
`(X − 2) ^ ((p − 1) / 2)`. -/
theorem map_minpoly_two_mul_cos_prime (hp2 : p ≠ 2) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi / p))).map (Int.castRingHom (ZMod p)) =
      (X - C 2) ^ ((p - 1) / 2) := by
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  have he : p - 1 = 2 * ((p - 1) / 2) := by obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  have hc := cyclotomic_mul_prime_pow_eq (AlgebraicClosure (ZMod p))
    (Nat.Prime.not_dvd_one hp.out) (k := 1) one_pos
  rw [pow_one, mul_one, pow_zero, cyclotomic_one] at hc
  have := map_minpoly_two_mul_cos_of_cyclotomic (p := p) (e := (p - 1) / 2) h3 1 (one_mul _)
    (by have := two_mul_natDegree_minpoly_two_mul_cos h3; rw [Nat.totient_prime hp.out] at this
        omega)
    (by rw [hc, map_one, C_1, ← he])
  rwa [mul_one] at this

/-- Modulo an odd prime `p`, the minimal polynomial of `2 cos (π / p)` reduces to
`(X + 2) ^ ((p − 1) / 2)`. -/
theorem map_minpoly_two_mul_cos_two_mul_prime (hp2 : p ≠ 2) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi / (2 * p : ℕ)))).map (Int.castRingHom (ZMod p)) =
      (X + C 2) ^ ((p - 1) / 2) := by
  have h3 : 3 ≤ 2 * p := by have := hp.out.two_le; omega
  have he : p - 1 = 2 * ((p - 1) / 2) := by obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  have hc := cyclotomic_mul_prime_pow_eq (AlgebraicClosure (ZMod p))
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)) (k := 1) one_pos
  rw [pow_one, pow_zero, cyclotomic_two, mul_comm] at hc
  have := map_minpoly_two_mul_cos_of_cyclotomic (p := p) (e := (p - 1) / 2) h3 (-1)
    (by rw [neg_mul_neg, one_mul])
    (by
      have := two_mul_natDegree_minpoly_two_mul_cos h3
      rw [Nat.totient_mul (Nat.coprime_comm.1 ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2)),
        Nat.totient_two, Nat.totient_prime hp.out] at this
      omega)
    (by rw [hc, map_neg, map_one, C_neg, C_1, sub_neg_eq_add, ← he])
  rwa [mul_neg, mul_one, C_neg, sub_neg_eq_add] at this

end Reduction

end Polynomial
