/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Inequalities.AMGM

/-!
# Minkowski's inequality for the geometric mean

For `n = |ι|` and indeterminates `xᵢ = X (inl i)`, `yᵢ = X (inr i)`:

* **Minkowski's inequality for the geometric mean** (`SoS.Derives.minkowski_geom_mean`):
  `{xᵢ ≥ 0, yᵢ ≥ 0} ⊢ (∏ᵢ xᵢ + ∏ᵢ yᵢ)^n ≤ ∏ᵢ (xᵢ^n + yᵢ^n)`, in degree `n²`, with at most `n`
  hypotheses in each term of the proof, and size `4 (n - 1) 2^n`. At `xᵢ = Xᵢ^{1/n}`,
  `yᵢ = Yᵢ^{1/n}` it is
  the superadditivity `(∏ᵢ Xᵢ)^{1/n} + (∏ᵢ Yᵢ)^{1/n} ≤ (∏ᵢ (Xᵢ + Yᵢ))^{1/n}` of the geometric mean.

**Proof.** Expanding both sides over the subsets `I ⊆ ι`,
`∏ᵢ (xᵢ^n + yᵢ^n) = ∑_I w_I^n` and `(∏ᵢ xᵢ + ∏ᵢ yᵢ)^n = ∑_I (∏ᵢ xᵢ)^{|I|} (∏ᵢ yᵢ)^{n-|I|}`, for
`w_I = ∏_{i ∈ I} xᵢ ∏_{i ∉ I} yᵢ`. Identify `ι` with `ℤ/n` and let `z_{I,t} = w_{I+t}` for the
translates `I + t`, `t ∈ ℤ/n`. Translation is a bijection of the subsets, so
`∑_I ∑_t z_{I,t}^n = n ∑_I w_I^n`, and each `i` lies in `I + t` for exactly `|I|` values of `t`, so
`∏_t z_{I,t} = (∏ᵢ xᵢ)^{|I|} (∏ᵢ yᵢ)^{n-|I|}`. Hence

  `n (∏ᵢ (xᵢ^n + yᵢ^n) - (∏ᵢ xᵢ + ∏ᵢ yᵢ)^n) = ∑_I (∑_t z_{I,t}^n - n ∏_t z_{I,t})`,

a sum of instances of AM–GM for powers (`SoS.Derives.amgm_pow_of_nonneg`), with at most one
hypothesis in each term of the proof, where each `z_{I,t} ≥ 0` is a product of `n` hypotheses.

## References

* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Minkowski

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [NeZero (Fintype.card ι)]

/-- The translation `i ↦ i + t` of `ι ≅ ℤ/n`. -/
private noncomputable def shift (t : ι) : Equiv.Perm ι :=
  ((Fintype.equivFin ι).trans (Equiv.addRight (Fintype.equivFin ι t))).trans
    (Fintype.equivFin ι).symm

/-- The translates `t ↦ i + t` of a fixed `i`. -/
private noncomputable def shiftAt (i : ι) : Equiv.Perm ι :=
  ((Fintype.equivFin ι).trans (Equiv.addLeft (Fintype.equivFin ι i))).trans
    (Fintype.equivFin ι).symm

omit [DecidableEq ι] in
private theorem shift_apply (t i : ι) : shift t i = shiftAt i t := rfl

/-- The variables of `z_{I,t} = ∏_{i ∈ I} x_{i+t} ∏_{i ∉ I} y_{i+t}`. -/
private noncomputable def var (I : Finset ι) (t i : ι) : ι ⊕ ι :=
  if i ∈ I then Sum.inl (shift t i) else Sum.inr (shift t i)

/-- `w_I = ∏_{i ∈ I} xᵢ ∏_{i ∉ I} yᵢ`. -/
private noncomputable def weight (I : Finset ι) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∏ i, if i ∈ I then X (Sum.inl i) else X (Sum.inr i)

/-- `z_{I,t} = w_{I+t}`. -/
private theorem prod_var (I : Finset ι) (t : ι) :
    ∏ i, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ) = weight ((shift t).finsetCongr I) := by
  refine Eq.trans ?_ (Equiv.prod_comp (shift t) _)
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [var, Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_apply_apply, apply_ite X]

/-- `∏_t z_{I,t} = (∏ᵢ xᵢ)^{|I|} (∏ᵢ yᵢ)^{n-|I|}`. -/
private theorem prod_prod_var (I : Finset ι) :
    ∏ t, ∏ i, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ) =
      (∏ i, X (Sum.inl i)) ^ #I * (∏ i, X (Sum.inr i)) ^ (Fintype.card ι - #I) := by
  rw [prod_comm]
  have h : ∀ i, ∏ t, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ) =
      if i ∈ I then ∏ j, X (Sum.inl j) else ∏ j, X (Sum.inr j) := fun i ↦ by
    simp only [var, shift_apply]
    split_ifs
    · exact Equiv.prod_comp (shiftAt i) fun j ↦ (X (Sum.inl j) : MvPolynomial (ι ⊕ ι) ℝ)
    · exact Equiv.prod_comp (shiftAt i) fun j ↦ (X (Sum.inr j) : MvPolynomial (ι ⊕ ι) ℝ)
  rw [prod_congr rfl fun i _ ↦ h i, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    univ_inter, filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ I),
    card_univ]

/-- `n (∏ᵢ (xᵢ^n + yᵢ^n) - (∏ᵢ xᵢ + ∏ᵢ yᵢ)^n) = ∑_I (∑_t z_{I,t}^n - n ∏_t z_{I,t})`. -/
private theorem sum_amgm_eq :
    ∑ I : Finset ι, (∑ t, (∏ i, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ)) ^ Fintype.card ι -
        C (Fintype.card ι : ℝ) * ∏ t, ∏ i, X (var I t i)) =
      C (Fintype.card ι : ℝ) * (∏ i, (X (Sum.inl i) ^ Fintype.card ι +
        X (Sum.inr i) ^ Fintype.card ι) - (∏ i, X (Sum.inl i) + ∏ i, X (Sum.inr i)) ^
          Fintype.card ι) := by
  have h₁ : ∀ t : ι, ∑ I : Finset ι, (∏ i, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ)) ^
      Fintype.card ι = ∑ I : Finset ι, weight I ^ Fintype.card ι := fun t ↦ by
    simp only [prod_var]
    exact Equiv.sum_comp (shift t).finsetCongr fun I ↦ weight I ^ Fintype.card ι
  have h₂ : ∑ I : Finset ι, weight I ^ Fintype.card ι =
      ∏ i, (X (Sum.inl i) ^ Fintype.card ι + X (Sum.inr i) ^ Fintype.card ι) := by
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [weight, ← prod_pow]
    simp only [ite_pow]
    rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter]
  have h₃ : ∑ I : Finset ι, (∏ i, X (Sum.inl i)) ^ #I *
      (∏ i, (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) ℝ)) ^ (Fintype.card ι - #I) =
      (∏ i, X (Sum.inl i) + ∏ i, X (Sum.inr i)) ^ Fintype.card ι := by
    rw [← powerset_univ, ← card_univ, sum_pow_mul_eq_add_pow]
  rw [sum_sub_distrib, sum_comm, sum_congr rfl fun t _ ↦ h₁ t, sum_const, card_univ, h₂, ← mul_sum,
    sum_congr rfl fun I _ ↦ prod_prod_var I, h₃, nsmul_eq_mul, ← map_natCast C, mul_sub]

/-- Each `∑_t z_{I,t}^n - n ∏_t z_{I,t}` is an instance of AM–GM for powers, with each hypothesis
`z_{I,t} ≥ 0` a product of `n` hypotheses `xᵢ ≥ 0` and `yᵢ ≥ 0`. -/
private theorem derives_amgm (I : Finset ι) :
    Derives (System.ineqs (Set.range X) : System (ι ⊕ ι)) (Fintype.card ι ^ 2) (Fintype.card ι)
      (4 * Fintype.card ι * (Fintype.card ι - 1))
      (∑ t, (∏ i, (X (var I t i) : MvPolynomial (ι ⊕ ι) ℝ)) ^ Fintype.card ι -
        C (Fintype.card ι : ℝ) * ∏ t, ∏ i, X (var I t i)) := by
  have hA := Derives.amgm_pow_of_nonneg (univ : Finset ι)
  rw [card_univ] at hA
  have h := hA.apply (A := (System.ineqs (Set.range X) : System (ι ⊕ ι)))
    (fun t ↦ ∏ i, X (var I t i)) (e := Fintype.card ι) (L := 1) (c := 1) (d := 0)
    (q' := Fintype.card ι) (fun t ↦ (totalDegree_prod_X _ _).le) le_rfl
    (fun t ↦ (coeffNorm1_prod_X _ _).le) le_rfl
    (fun b hb ↦ by
      obtain ⟨t, -, rfl⟩ := hb
      rw [aeval_X, add_zero, one_mul, totalDegree_prod_X, card_univ, coeffNorm1_prod_X]
      have := Derives.prod univ fun i (_ : i ∈ univ) ↦
        Derives.of_mem (A := (System.ineqs (Set.range X) : System (ι ⊕ ι))) (k := 1) (q := 1)
          (p := X (var I t i)) ⟨_, rfl⟩ (totalDegree_X _).le
      simpa [coeffNorm1_X] using this)
    (fun b hb ↦ by simp at hb)
  simpa only [mul_zero, add_zero, one_pow, one_mul, sq, map_sub, map_sum, map_mul, map_pow,
    map_prod, aeval_X, aeval_C, algebraMap_eq] using h

end Minkowski

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Minkowski's inequality for the geometric mean** `(∏ᵢ xᵢ + ∏ᵢ yᵢ)^n ≤ ∏ᵢ (xᵢ^n + yᵢ^n)`,
`n = |ι|`, for indeterminates `xᵢ = X (inl i)` and `yᵢ = X (inr i)`: from the hypotheses `xᵢ ≥ 0`
and `yᵢ ≥ 0`, in degree `n²`, with at most `n` hypotheses in each term of the proof, and size
`4 (n - 1) 2^n`.

Known; SoS proof in [FH14, Theorem 6] (as stated, with up to `2n` hypotheses in each term of the
proof); here
at most `n`. -/
theorem minkowski_geom_mean :
    Derives (System.ineqs (Set.range X) : System (ι ⊕ ι)) (Fintype.card ι ^ 2) (Fintype.card ι)
      (4 * (Fintype.card ι - 1 : ℕ) * 2 ^ Fintype.card ι)
      (∏ i, (X (Sum.inl i) ^ Fintype.card ι + X (Sum.inr i) ^ Fintype.card ι) -
        (∏ i, X (Sum.inl i) + ∏ i, X (Sum.inr i)) ^ Fintype.card ι) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    rw [hn]
    simpa using zero (System.ineqs (Set.range X) : System (ι ⊕ ι)) 0 0 le_rfl
  have : NeZero (Fintype.card ι) := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hsum := (sum (univ : Finset (Finset ι)) fun I _ ↦ Minkowski.derives_amgm I).C_mul
    (inv_nonneg.2 hn'.le)
  refine (hsum.mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_sub hn]
    field_simp
    push_cast
    ring
  · rw [Minkowski.sum_amgm_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn'.ne', C_1,
      one_mul]

end Derives

end SoS
