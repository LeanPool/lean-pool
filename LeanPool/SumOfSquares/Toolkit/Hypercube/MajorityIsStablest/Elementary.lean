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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Smoothing
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Means
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Parameters

/-!
# Majority is Stablest: the elementary regimes

For `ρ`-correlated `x, y` (`SoS.Cube.corrWeight`), `0 ≤ ρ ≤ 1`, `n = |ι|`, and the truth tables
`f(x) = X (inl x)`, `g(y) = X (inr y)`, from any system containing the box (`SoS.boxSystem`) and
the mean equalities `f̂(∅) = μ`, `ĝ(∅) = ν`, `|μ|, |ν| ≤ 1`, in degree `2` with at most two
hypotheses in each term of the proof:

* `E[f(x) g(y)] ≤ min(μ, ν)`, with size `4` (`SoS.MIS.derives_min_sub`);
* `E[f(x) g(y)] ≤ μ ν + ρ/4`, with size `3 · 2ⁿ + 9` (`SoS.MIS.derives_mul_add_sub`).

With the influence term added as a sum of squares, they prove Majority is Stablest for `κ ≥ ρ/4`,
and its bound with any `J ≤ 1` in place of `J_ρ(μ, ν)` for `κ ≥ min(μ, ν) - J`, in the degree,
width, and size of the headline (`SoS.MIS.derives_regime_rho`, `SoS.MIS.derives_regime_min`).
Raising the cutoff and the coefficient of the influence term,
`(c'/2) (Inf^{≤d'})² - (c/2) (Inf^{≤d})²` for `c ≤ c'` and `d ≤ d'`, is a sum of squares
(`SoS.MIS.derives_lowInf_sq_mono`).

**Proof.** Modulo the means, `min(μ, ν) - E[f(x) g(y)]` is `E[f(x) (1 - g(y))]` or
`E[(1 - f(x)) g(y)]`, and `μ ν + ρ/4 - E[f(x) g(y)]` is the sum of
`∑_{S ≠ ∅} ((ρ/2) (f̂(S)² + ĝ(S)²) - ρ^{|S|} f̂(S) ĝ(S))`, `(ρ/2) (1/4 - Var f)`, and
`(ρ/2) (1/4 - Var g)`, with `Var ≤ 1/4` on the box (`SoS.MIS.derives_quarter_sub_var`). Then
`μ ν ≤ J_ρ(μ, ν)` for Borell's function `J_ρ` (`SoS.Gaussian.Borell.kernel`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset SoS.Gaussian.Borell

namespace MIS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : System ((ι → Bool) ⊕ (ι → Bool))}
  {μ ν ρ : ℝ}

/-! ### Correlated averages of the truth tables -/

/-- `E[f(x) g(y)] = f̂(∅) ĝ(∅) + ∑_{T ≠ ∅} ρ^{|T|} f̂(T) ĝ(T)`. -/
theorem sum_corrWeight_mul_X_eq (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight ρ x y) *
        (X (Sum.inl x) * X (Sum.inr y) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
      rename Sum.inl (Cube.coeff ∅) * rename Sum.inr (Cube.coeff ∅) +
        ∑ T ∈ univ.erase (∅ : Finset ι),
          C (ρ ^ T.card) * (rename Sum.inl (Cube.coeff T) * rename Sum.inr (Cube.coeff T)) := by
  have h := Cube.sum_corrWeight_mul_fourier (R := MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) ρ
    (fun S ↦ rename Sum.inl (Cube.coeff S)) (fun S ↦ rename Sum.inr (Cube.coeff S))
  simp only [algebraMap_eq] at h
  simp_rw [Cube.X_eq_sum_rename_coeff Sum.inl, Cube.X_eq_sum_rename_coeff Sum.inr]
  rw [h, ← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero, C_1, one_mul]

/-- `E[f(x) (1 - g(y))] = E f - E[f(x) g(y)]`. -/
private theorem sum_corrWeight_mul_one_sub_right (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight ρ x y) *
        (X (Sum.inl x) * (1 - X (Sum.inr y)) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
      rename Sum.inl (Cube.coeff ∅) - ∑ x : ι → Bool, ∑ y : ι → Bool,
        C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y)) := by
  have h : ∀ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight ρ x y) *
      (X (Sum.inl x) * (1 - X (Sum.inr y)) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * X (Sum.inl x) -
          ∑ y, C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y)) := by
    intro x
    rw [← Cube.sum_corrWeight_right ρ x, map_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ ↦ by ring
  simp_rw [h, sum_sub_distrib, ← mul_sum, Cube.rename_coeff_empty]

/-- `E[(1 - f(x)) g(y)] = E g - E[f(x) g(y)]`. -/
private theorem sum_corrWeight_mul_one_sub_left (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight ρ x y) *
        ((1 - X (Sum.inl x)) * X (Sum.inr y) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
      rename Sum.inr (Cube.coeff ∅) - ∑ x : ι → Bool, ∑ y : ι → Bool,
        C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y)) := by
  have h : ∀ y : ι → Bool, ∑ x : ι → Bool, C (Cube.corrWeight ρ x y) *
      ((1 - X (Sum.inl x)) * X (Sum.inr y) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * X (Sum.inr y) -
          ∑ x, C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y)) := by
    intro y
    rw [← Cube.sum_corrWeight_left ρ y, map_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [sum_comm, sum_comm (f := fun x y ↦ C (Cube.corrWeight ρ x y) * (X (Sum.inl x) *
    (X (Sum.inr y) : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ)))]
  simp_rw [h, sum_sub_distrib, ← mul_sum, Cube.rename_coeff_empty]

private theorem sum_sum_corrWeight_mul (ρ b : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, Cube.corrWeight ρ x y * b = b := by
  simp_rw [← sum_mul, Cube.sum_sum_corrWeight, one_mul]

/-! ### Multiples of the mean equalities -/

/-- A mean equality `f = m`, as a proof of `m - f ≥ 0`. -/
private theorem derives_C_sub_mean {σ : Type*} {A : System σ} {f : MvPolynomial σ ℝ} {m : ℝ}
    (hf : f - C m ∈ A.eq) (hfd : f.totalDegree ≤ 1) (hfn : coeffNorm1 f ≤ 1) (hm : |m| ≤ 1) :
    Derives A 2 2 2 (C m - f) := by
  have h := (DerivesEq.of_mem hf ((totalDegree_sub_le_of_le hfd (totalDegree_C m).le).trans
    (by simp : max 1 0 ≤ 2))).neg.derives (q := 2)
  rw [neg_sub] at h
  exact h.mono_size ((coeffNorm1_sub_le_of_le hfn (coeffNorm1_C m).le).trans (by linarith))

/-- `-r (f - m)` for a mean equality `f = m`, `deg r ≤ 1`, `‖r‖₁ ≤ 1`. -/
private theorem derives_neg_mul_mean {σ : Type*} {A : System σ} {f r : MvPolynomial σ ℝ} {m : ℝ}
    (hf : f - C m ∈ A.eq) (hfd : f.totalDegree ≤ 1) (hfn : coeffNorm1 f ≤ 1) (hm : |m| ≤ 1)
    (hrd : r.totalDegree ≤ 1) (hrn : coeffNorm1 r ≤ 1) :
    Derives A 2 2 2 (-(r * (f - C m))) := by
  have hd := (totalDegree_sub_le_of_le hfd (totalDegree_C m).le).trans (by simp : max 1 0 ≤ 1)
  refine ((DerivesEq.ideal hf r (k := 2) (by omega)).neg.derives (q := 2)).mono_size ?_
  have h1 := coeffNorm1_sub_le_of_le hfn (coeffNorm1_C m).le
  have h2 := coeffNorm1_nonneg (f - C m)
  have h3 := coeffNorm1_nonneg r
  nlinarith

/-! ### `E[f(x) g(y)] ≤ min(μ, ν)` -/

/-- `E[f(x) g(y)] ≤ μ`. -/
private theorem derives_mean_inl_sub (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hμ : |μ| ≤ 1) :
    Derives A 2 2 4 (C μ - ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have h1 := Derives.sum univ fun x _ ↦ Derives.sum univ fun y _ ↦
    ((derives_X_mul_one_sub_X (Sum.inl x) (Sum.inr y)).of_subset hA).C_mul
      (Cube.corrWeight_nonneg (abs_le.2 ⟨by linarith, hρ1⟩) x y)
  rw [sum_corrWeight_mul_one_sub_right, sum_sum_corrWeight_mul] at h1
  have h2 := derives_C_sub_mean hμA (Cube.totalDegree_rename_coeff_le _ ∅)
    (Cube.coeffNorm1_rename_coeff_le _ ∅) hμ
  refine ((h1.add h2).mono_size (by norm_num)).congr (by ring)

/-- `E[f(x) g(y)] ≤ ν`. -/
private theorem derives_mean_inr_sub (hA : boxSystem _ ⊆ A)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hν : |ν| ≤ 1) :
    Derives A 2 2 4 (C ν - ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have h1 := Derives.sum univ fun x _ ↦ Derives.sum univ fun y _ ↦
    ((derives_X_mul_one_sub_X (Sum.inr y) (Sum.inl x)).of_subset hA).C_mul
      (Cube.corrWeight_nonneg (abs_le.2 ⟨by linarith, hρ1⟩) x y)
  have e : ∀ x y : ι → Bool, (X (Sum.inr y) * (1 - X (Sum.inl x)) :
      MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) = (1 - X (Sum.inl x)) * X (Sum.inr y) :=
    fun _ _ ↦ mul_comm _ _
  simp_rw [e] at h1
  rw [sum_corrWeight_mul_one_sub_left, sum_sum_corrWeight_mul] at h1
  have h2 := derives_C_sub_mean hνA (Cube.totalDegree_rename_coeff_le _ ∅)
    (Cube.coeffNorm1_rename_coeff_le _ ∅) hν
  refine ((h1.add h2).mono_size (by norm_num)).congr (by ring)

/-- `E[f(x) g(y)] ≤ min(μ, ν)` for `ρ`-correlated `x, y`, `0 ≤ ρ ≤ 1`. -/
theorem derives_min_sub (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) :
    Derives A 2 2 4 (C (min μ ν) - ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  rcases le_total μ ν with h | h
  · rw [min_eq_left h]
    exact derives_mean_inl_sub hA hμA hρ0 hρ1 hμ
  · rw [min_eq_right h]
    exact derives_mean_inr_sub hA hνA hρ0 hρ1 hν

/-! ### `E[f(x) g(y)] ≤ μ ν + ρ/4` -/

/-- The squares of the nonempty Fourier coefficients, `(ρ/2) (f̂(T)² + ĝ(T)²) - ρ^{|T|} f̂(T) ĝ(T)`
summed, as a sum of squares. -/
private theorem derives_sum_erase_sq (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Derives A 2 2 (3 * 2 ^ Fintype.card ι)
      (∑ T ∈ univ.erase (∅ : Finset ι),
        (C (ρ ^ T.card / 2) * (rename Sum.inl (Cube.coeff T) - rename Sum.inr (Cube.coeff T)) ^ 2 +
          C ((ρ - ρ ^ T.card) / 2) *
            (rename Sum.inl (Cube.coeff T) ^ 2 + rename Sum.inr (Cube.coeff T) ^ 2))) := by
  have hd := Cube.totalDegree_rename_coeff_le (ι := ι) (σ := (ι → Bool) ⊕ (ι → Bool))
  have hn := Cube.coeffNorm1_rename_coeff_le (ι := ι) (σ := (ι → Bool) ⊕ (ι → Bool))
  have hpow : ∀ T ∈ univ.erase (∅ : Finset ι), ρ ^ T.card ≤ ρ := fun T hT ↦
    pow_le_of_le_one hρ0 hρ1 (card_pos.2 (nonempty_of_ne_empty (ne_of_mem_erase hT))).ne'
  refine Derives.of_isSumSq _ (IsSumSq.sum fun T hT ↦ ?_) ?_ ?_
  · exact (isSumSq_C_mul (by positivity) (IsSumSq.sq _)).add (isSumSq_C_mul
      (by linarith [hpow T hT]) ((IsSumSq.sq _).add (IsSumSq.sq _)))
  · refine totalDegree_finsetSum_le fun T _ ↦ (totalDegree_add_le_of_le ((totalDegree_C_mul_le _
      _).trans (totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le (hd _ T) (hd _ T))))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_add_le_of_le (totalDegree_pow_le_of_le 2
        (hd _ T)) (totalDegree_pow_le_of_le 2 (hd _ T))))).trans (by simp)
  · refine (coeffNorm1_sum_le_card_mul _ _ (b := 3) fun T hT ↦ ?_).trans ?_
    · have h1 := pow_le_one₀ (n := T.card) hρ0 hρ1
      have h2 := hpow T hT
      refine (coeffNorm1_add_le_of_le (b := (ρ - ρ ^ T.card) / 2 * (1 ^ 2 + 1 ^ 2))
        (a := ρ ^ T.card / 2 * (1 + 1) ^ 2) ?_ ?_).trans (by linarith)
      · rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le (hn _ T) (hn _ T)) 2
      · rw [coeffNorm1_C_mul, abs_of_nonneg (by linarith)]
        gcongr
        exact coeffNorm1_add_le_of_le (coeffNorm1_pow_le_of_le (hn _ T) 2)
          (coeffNorm1_pow_le_of_le (hn _ T) 2)
    · have : ((univ.erase (∅ : Finset ι)).card : ℝ) ≤ 2 ^ Fintype.card ι := by
        exact_mod_cast (card_erase_le).trans (by rw [card_univ, Fintype.card_finset])
      linarith

/-- `(ρ/2) (1/4 - Var f)` for a renamed truth table, from the box. -/
private theorem derives_quarter_sub_var_rename (hA : boxSystem _ ⊆ A) (hρ0 : 0 ≤ ρ)
    (e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)) :
    Derives A 2 2 (ρ / 2 * 5) (C (ρ / 2) * (C (1 / 4) -
      ∑ T ∈ univ.erase (∅ : Finset ι), rename e (Cube.coeff T) ^ 2)) := by
  refine (((derives_rename_boxSystem derives_quarter_sub_var e).of_subset hA).C_mul
    (by positivity : 0 ≤ ρ / 2)).congr ?_
  rw [Cube.var_eq, map_sub, rename_C, map_sum]
  simp_rw [map_pow]

/-- `E[f(x) g(y)] ≤ μ ν + ρ/4` for `ρ`-correlated `x, y`, `0 ≤ ρ ≤ 1`. -/
theorem derives_mul_add_sub (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) :
    Derives A 2 2 (3 * 2 ^ Fintype.card ι + 9)
      (C (μ * ν + ρ / 4) - ∑ x : ι → Bool, ∑ y : ι → Bool,
        C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have hd := Cube.totalDegree_rename_coeff_le (ι := ι) (σ := (ι → Bool) ⊕ (ι → Bool))
  have hn := Cube.coeffNorm1_rename_coeff_le (ι := ι) (σ := (ι → Bool) ⊕ (ι → Bool))
  have he₁ := derives_neg_mul_mean hμA (hd Sum.inl ∅) (hn Sum.inl ∅) hμ (hd Sum.inr ∅)
    (hn Sum.inr ∅)
  have he₂ := derives_neg_mul_mean hνA (hd Sum.inr ∅) (hn Sum.inr ∅) hν
    ((totalDegree_C μ).trans_le zero_le_one) ((coeffNorm1_C μ).trans_le hμ)
  have h := ((((derives_sum_erase_sq hρ0 hρ1).add (derives_quarter_sub_var_rename hA hρ0
    Sum.inl)).add (derives_quarter_sub_var_rename hA hρ0 Sum.inr)).add he₁).add he₂
  refine (h.mono_size (by linarith)).congr ?_
  rw [sum_corrWeight_mul_X_eq]
  have hT : ∀ T : Finset ι, C (ρ ^ T.card / 2) * (rename Sum.inl (Cube.coeff T) -
      rename Sum.inr (Cube.coeff T)) ^ 2 + C ((ρ - ρ ^ T.card) / 2) *
        (rename Sum.inl (Cube.coeff T) ^ 2 + rename Sum.inr (Cube.coeff T) ^ 2) =
      C (ρ / 2) * rename Sum.inl (Cube.coeff T) ^ 2 +
          C (ρ / 2) * rename Sum.inr (Cube.coeff T) ^ 2 -
        C (ρ ^ T.card) * (rename Sum.inl (Cube.coeff T) * rename Sum.inr (Cube.coeff T)) := by
    intro T
    apply MvPolynomial.funext
    intro v
    simp only [map_add, map_sub, map_mul, map_pow, eval_C]
    ring
  simp_rw [hT, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  apply MvPolynomial.funext
  intro v
  simp only [map_add, map_sub, map_mul, map_neg, eval_C]
  ring

/-! ### The influence term -/

section Influence

variable {σ : Type*}

private theorem rename_lowInf_sq_bounds (e : (ι → Bool) → σ) (d : ℕ) (i : ι) :
    (rename e (Cube.lowInf d i) ^ 2).totalDegree ≤ 4 ∧
      coeffNorm1 (rename e (Cube.lowInf d i) ^ 2) ≤ 4 ^ Fintype.card ι := by
  refine ⟨totalDegree_pow_le_of_le 2 ((totalDegree_rename_le _ _).trans
    (Cube.totalDegree_sum_coeff_sq_le (fun S ↦ i ∈ S ∧ S.card ≤ d))), ?_⟩
  refine (coeffNorm1_pow_le_of_le ((coeffNorm1_rename_le _ _).trans
    (Cube.coeffNorm1_sum_coeff_sq_le (fun S ↦ i ∈ S ∧ S.card ≤ d))) 2).trans_eq ?_
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- `(c/2) ∑ᵢ (Inf_i^{≤d}[f]² + Inf_i^{≤d}[g]²)`, a sum of squares. -/
private theorem derives_lowInf_sq (A : System ((ι → Bool) ⊕ (ι → Bool))) {c : ℝ} (hc : 0 ≤ c)
    (d : ℕ) :
    Derives A 4 0 (c * Fintype.card ι * 4 ^ Fintype.card ι)
      (C (c / 2) * (∑ i, rename Sum.inl (Cube.lowInf d i) ^ 2 +
        ∑ i, rename Sum.inr (Cube.lowInf d i) ^ 2)) := by
  refine Derives.of_isSumSq A (isSumSq_C_mul (by positivity)
    ((IsSumSq.sum_sq _ _).add (IsSumSq.sum_sq _ _))) ?_ ?_
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_add_le_of_le
      (totalDegree_finsetSum_le fun i _ ↦ (rename_lowInf_sq_bounds _ d i).1)
      (totalDegree_finsetSum_le fun i _ ↦ (rename_lowInf_sq_bounds _ d i).1) |>.trans (by simp))
  · rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    have h := coeffNorm1_add_le_of_le
      (coeffNorm1_sum_le_card_mul univ _ fun i _ ↦
        (rename_lowInf_sq_bounds (σ := (ι → Bool) ⊕ (ι → Bool)) Sum.inl d i).2)
      (coeffNorm1_sum_le_card_mul univ _ fun i _ ↦
        (rename_lowInf_sq_bounds (σ := (ι → Bool) ⊕ (ι → Bool)) Sum.inr d i).2)
    rw [card_univ] at h
    nlinarith

/-- Raising the cutoff and the coefficient of the influence term: for `0 ≤ c ≤ c'` and `d ≤ d'`,
`(c'/2) ∑ᵢ (Inf_i^{≤d'}[f]² + Inf_i^{≤d'}[g]²) - (c/2) ∑ᵢ (Inf_i^{≤d}[f]² + Inf_i^{≤d}[g]²)` is a
sum of squares. -/
theorem derives_lowInf_sq_mono (A : System ((ι → Bool) ⊕ (ι → Bool))) {c c' : ℝ}
    (hc : 0 ≤ c) (hcc : c ≤ c') {d d' : ℕ} (hdd : d ≤ d') :
    Derives A 4 0 (2 * (c' * Fintype.card ι * 4 ^ Fintype.card ι))
      (C (c' / 2) * (∑ i, rename Sum.inl (Cube.lowInf d' i) ^ 2 +
          ∑ i, rename Sum.inr (Cube.lowInf d' i) ^ 2) -
        C (c / 2) * (∑ i, rename Sum.inl (Cube.lowInf d i) ^ 2 +
          ∑ i, rename Sum.inr (Cube.lowInf d i) ^ 2)) := by
  have h1 := derives_lowInf_sq A (hc.trans hcc) d'
  have h2 := derives_lowInf_sq A hc d
  have hterm : ∀ (e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)) (i : ι),
      IsSumSq (C (c' / 2) * rename e (Cube.lowInf d' i) ^ 2 -
        C (c / 2) * rename e (Cube.lowInf d i) ^ 2) := by
    intro e i
    have hY := (Cube.isSumSq_lowInf d i).map (rename e)
    have hΔ := (Cube.isSumSq_lowInf_sub hdd i).map (rename e)
    have e1 : C (c' / 2) * rename e (Cube.lowInf d' i) ^ 2 -
        C (c / 2) * rename e (Cube.lowInf d i) ^ 2 =
          C ((c' - c) / 2) * rename e (Cube.lowInf d i) ^ 2 +
            (C c' * (rename e (Cube.lowInf d i) * rename e (Cube.lowInf d' i - Cube.lowInf d i)) +
              C (c' / 2) * rename e (Cube.lowInf d' i - Cube.lowInf d i) ^ 2) := by
      rw [map_sub]
      apply MvPolynomial.funext
      intro v
      simp only [map_add, map_sub, map_mul, map_pow, eval_C]
      ring
    rw [e1]
    exact (isSumSq_C_mul (by linarith) (IsSumSq.sq _)).add ((isSumSq_C_mul (by linarith)
      (hY.mul hΔ)).add (isSumSq_C_mul (by linarith) (IsSumSq.sq _)))
  have hsplit : (C (c' / 2) * (∑ i, rename Sum.inl (Cube.lowInf d' i) ^ 2 +
      ∑ i, rename Sum.inr (Cube.lowInf d' i) ^ 2) - C (c / 2) * (∑ i, rename Sum.inl
        (Cube.lowInf d i) ^ 2 + ∑ i, rename Sum.inr (Cube.lowInf d i) ^ 2) :
          MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) =
      ∑ i, (C (c' / 2) * rename Sum.inl (Cube.lowInf d' i) ^ 2 -
        C (c / 2) * rename Sum.inl (Cube.lowInf d i) ^ 2) +
      ∑ i, (C (c' / 2) * rename Sum.inr (Cube.lowInf d' i) ^ 2 -
        C (c / 2) * rename Sum.inr (Cube.lowInf d i) ^ 2) := by
    simp only [sum_sub_distrib, ← mul_sum]
    ring
  refine Derives.of_isSumSq A ?_ ?_ ?_
  · rw [hsplit]
    exact (IsSumSq.sum fun i _ ↦ hterm _ i).add (IsSumSq.sum fun i _ ↦ hterm _ i)
  · exact (totalDegree_sub_le_of_le h1.totalDegree_le h2.totalDegree_le).trans (by simp)
  · refine (coeffNorm1_sub_le_of_le h1.coeffNorm1_le h2.coeffNorm1_le).trans ?_
    have : c * Fintype.card ι * 4 ^ Fintype.card ι ≤ c' * Fintype.card ι * 4 ^ Fintype.card ι := by
      gcongr
    linarith

end Influence

/-! ### The two regimes -/

/-- The sizes of the elementary regimes are dominated by the size of the headline. -/
private theorem elementary_size_le {n D : ℕ} {c ρ Z : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hZ : Z ≤ 3 * 2 ^ n + 12) :
    Z + c * n * 4 ^ n ≤ 2 ^ 12 * (n + 1) * 16 ^ n * 64 ^ D * ((1 + c) / ρ) ^ 2 := by
  have hP : (1 : ℝ) ≤ 64 ^ D := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h4 : (4 : ℝ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hQ : (1 : ℝ) ≤ 16 ^ n := one_le_pow₀ (by norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hρc : 1 + c ≤ (1 + c) / ρ := by
    rw [le_div_iff₀ hρ0]
    nlinarith
  have hρc2 : 1 + c ≤ ((1 + c) / ρ) ^ 2 := by nlinarith
  set K := (n + 1 : ℝ) * 16 ^ n with hK
  have hK1 : 1 ≤ K := by nlinarith
  have hK2 : (2 : ℝ) ^ n ≤ K := by nlinarith
  have hK3 : (n : ℝ) * 4 ^ n ≤ K := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  have hR : 4096 * K * (1 + c) ≤ 2 ^ 12 * (n + 1) * 16 ^ n * 64 ^ D * ((1 + c) / ρ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hP hρc2 (by linarith) (by positivity)) hK0
    rw [hK] at this ⊢
    nlinarith
  have h1 : Z + c * n * 4 ^ n ≤ 15 * K + c * K := by
    nlinarith [mul_le_mul_of_nonneg_left hK3 hc]
  nlinarith [mul_nonneg hK0 hc]

/-- The regime `κ ≥ ρ/4`: `E[f(x) g(y)] ≤ μ ν + ρ/4 ≤ J_ρ(μ, ν) + κ`. -/
theorem derives_regime_rho {κ : ℝ} (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) (h : ρ / 4 ≤ κ) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Derives A (degree ρ κ) 8 (size (Fintype.card ι) ρ κ)
      (C (kernel ρ μ ν + κ) + C (influenceCoeff ρ κ / 2) *
          (∑ i, rename Sum.inl (Cube.lowInf (lowDegree ρ κ) i) ^ 2 +
            ∑ i, rename Sum.inr (Cube.lowInf (lowDegree ρ κ) i) ^ 2) -
        ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have hD := four_le_degree hρ hκ
  have hc := influenceCoeff_nonneg hρ hκ.1
  have hμ1 : |μ| ≤ 1 := abs_le.2 ⟨by linarith [hμ.1], hμ.2.le⟩
  have hν1 : |ν| ≤ 1 := abs_le.2 ⟨by linarith [hν.1], hν.2.le⟩
  have hJ0 := kernel_ge_product (t := ρ) hρ.1.le μ ν
  have h1 := ((derives_mul_add_sub hA hμA hνA hρ.1.le hρ.2.le hμ1 hν1).mono_degree
    (k' := degree ρ κ) (by omega)).mono_width (by norm_num : 2 ≤ 8)
  have h2 := (((Derives.one A).C_mul (c := kernel ρ μ ν + κ - (μ * ν + ρ / 4))
    (by linarith)).mono_degree (Nat.zero_le (degree ρ κ))).mono_width (Nat.zero_le 8)
  have h3 := ((derives_lowInf_sq A hc (lowDegree ρ κ)).mono_degree hD).mono_width (Nat.zero_le 8)
  refine (((h1.add h2).add h3).mono_size (elementary_size_le hρ.1 hρ.2.le hc ?_)).congr ?_
  · nlinarith [mul_le_mul hμ.2.le hν.2.le hν.1.le zero_le_one, hκ.2, hρ.1,
      kernel_le_mul_add (t := ρ) ⟨hρ.1.le, hρ.2⟩ μ ν]
  · apply MvPolynomial.funext
    intro v
    simp only [map_add, map_sub, map_mul, map_one, eval_C]
    ring

/-- The regime `κ ≥ min(μ, ν) - J` for a real `J ≤ 1`: `E[f(x) g(y)] ≤ min(μ, ν) ≤ J + κ`. -/
theorem derives_regime_min {κ J : ℝ} (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hJ : J ≤ 1) (h : min μ ν - J ≤ κ) :
    Derives A (degree ρ κ) 8 (size (Fintype.card ι) ρ κ)
      (C (J + κ) + C (influenceCoeff ρ κ / 2) *
          (∑ i, rename Sum.inl (Cube.lowInf (lowDegree ρ κ) i) ^ 2 +
            ∑ i, rename Sum.inr (Cube.lowInf (lowDegree ρ κ) i) ^ 2) -
        ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have hD := four_le_degree hρ hκ
  have hc := influenceCoeff_nonneg hρ hκ.1
  have hμ1 : |μ| ≤ 1 := abs_le.2 ⟨by linarith [hμ.1], hμ.2⟩
  have hν1 : |ν| ≤ 1 := abs_le.2 ⟨by linarith [hν.1], hν.2⟩
  have hm : 0 ≤ min μ ν := le_min hμ.1 hν.1
  have h1 := ((derives_min_sub hA hμA hνA hρ.1.le hρ.2.le hμ1 hν1).mono_degree
    (k' := degree ρ κ) (by omega)).mono_width (by norm_num : 2 ≤ 8)
  have h2 := (((Derives.one A).C_mul (c := J + κ - min μ ν)
    (by linarith)).mono_degree (Nat.zero_le (degree ρ κ))).mono_width (Nat.zero_le 8)
  have h3 := ((derives_lowInf_sq A hc (lowDegree ρ κ)).mono_degree hD).mono_width (Nat.zero_le 8)
  refine (((h1.add h2).add h3).mono_size (elementary_size_le hρ.1 hρ.2.le hc ?_)).congr ?_
  · have : (0 : ℝ) ≤ 3 * 2 ^ Fintype.card ι := by positivity
    linarith [hκ.2]
  · apply MvPolynomial.funext
    intro v
    simp only [map_add, map_sub, map_mul, map_one, eval_C]
    ring

end MIS

end SoS
