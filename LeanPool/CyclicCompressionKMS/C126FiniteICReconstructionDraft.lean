/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteICGlobalDraft

/-!
# Exact reconstruction and its error bound

Exact reconstruction holds for every Hermitian matrix, including
rank-deficient density matrices. The global l1 bound follows from the
finite entry partition and the four outcome errors. The empirical
reconstruction is used only as an estimator.
-/

@[expose] public section

noncomputable section
namespace C126FiniteICReconstructionDraft
open C126HaarChoiCoreDraft C126FiniteICMeasurementDraft C126FiniteICGlobalDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

theorem probability_coordinate {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    probability X (.inl i) = (c d)⁻¹ * (X i i).re := by
  change (pair ((c d)⁻¹ • outer (unit i)) X).re = _
  rw [pair_real_smul, pair_coordinate]
  simp [Complex.mul_re]

/-- Literal real Born formulas. The +I ray has the NEGATIVE imaginary term. -/
theorem probability_phase {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.IsHermitian) (q : Pair d) (imag minus : Bool) :
    probability X (pairOutcome q imag minus) = (2*c d)⁻¹ *
      ((X q.val.1 q.val.1).re + (X q.val.2 q.val.2).re +
        if imag then (if minus then 2*(X q.val.1 q.val.2).im
          else -2*(X q.val.1 q.val.2).im)
        else (if minus then -2*(X q.val.1 q.val.2).re
          else 2*(X q.val.1 q.val.2).re)) := by
  change (pair (((2*c d)⁻¹ : ℝ) • outer
    (ray q.val.1 q.val.2 (phase (imag,minus)))) X).re = _
  rw [pair_real_smul, pair_ray _ _ (ne_of_lt q.property), ← hX.apply q.val.2 q.val.1]
  cases imag <;> cases minus <;>
    simp [phase, Complex.mul_re, Complex.mul_im] <;> ring_nf <;> simp

theorem probability_real_difference {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.IsHermitian) (q : Pair d) :
    probability X (pairOutcome q false false) -
      probability X (pairOutcome q false true) =
        (2*c d)⁻¹ * (4*(X q.val.1 q.val.2).re) := by
  rw [probability_phase X hX q false false, probability_phase X hX q false true]
  simp; ring

/-- I-minus minus I-plus, not the reverse. No probability is divided by. -/
theorem probability_imag_difference {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.IsHermitian) (q : Pair d) :
    probability X (pairOutcome q true true) -
      probability X (pairOutcome q true false) =
        (2*c d)⁻¹ * (4*(X q.val.1 q.val.2).im) := by
  rw [probability_phase X hX q true true, probability_phase X hX q true false]
  simp; ring

theorem hermitian_diagonal_real {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.IsHermitian) (i : Fin d) : ((X i i).re : ℂ) = X i i := by
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im (hX.apply i i)
    change -(X i i).im = (X i i).im at hi
    change 0 = (X i i).im
    linarith

theorem reconstruct_lower {d : ℕ} (f : Outcome d → ℝ) (q : Pair d) :
    reconstruct f q.val.2 q.val.1 = star (reconstruct f q.val.1 q.val.2) := by
  simp [reconstruct, q.property, not_lt_of_ge q.property.le]

theorem reconstruct_isHermitian {d : ℕ} (f : Outcome d → ℝ) :
    (reconstruct f).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rcases lt_trichotomy i j with hij | hij | hji
  · rw [reconstruct_lower f ⟨(i,j),hij⟩, star_star]
  · subst j
    simp [reconstruct_diag]
  · exact (reconstruct_lower f ⟨(j,i),hji⟩).symm

theorem reconstruct_probability_upper {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (q : Pair d) :
    reconstruct (probability X) q.val.1 q.val.2 = X q.val.1 q.val.2 := by
  have hc : c d ≠ 0 := ne_of_gt (c_pos hd)
  rw [reconstruct_upper, probability_real_difference X hX q,
    probability_imag_difference X hX q]
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;>
    field_simp [hc] <;> ring

theorem reconstruct_probability_diagonal {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (i : Fin d) :
    reconstruct (probability X) i i = X i i := by
  have hc : c d ≠ 0 := ne_of_gt (c_pos hd)
  rw [reconstruct_diag, probability_coordinate, ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul]
  exact hermitian_diagonal_real X hX i

/-- EXACT reconstruction from the actual Born coordinates. Completeness,
reconstruction, and any l1 bound are conclusions, never public premises. -/
theorem reconstruct_probability {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) :
    reconstruct (probability X) = X := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hji
  · exact reconstruct_probability_upper hd X hX ⟨(i,j),hij⟩
  · subst j
    exact reconstruct_probability_diagonal hd X hX i
  · rw [reconstruct_lower (probability X) ⟨(j,i),hji⟩,
      reconstruct_probability_upper hd X hX ⟨(j,i),hji⟩]
    exact hX.apply i j

/-- IC injectivity already holds on all Hermitian matrices. -/
theorem probability_injective_hermitian {d : ℕ} (hd : 0 < d)
    (X Z : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (hZ : Z.IsHermitian)
    (h : probability X = probability Z) : X = Z := by
  calc
    X = reconstruct (probability X) := (reconstruct_probability hd X hX).symm
    _ = reconstruct (probability Z) := congrArg reconstruct h
    _ = Z := reconstruct_probability hd Z hZ

theorem complex_four_bound (a b s t : ℝ) :
    ‖((a-b : ℝ) : ℂ) + Complex.I * ((s-t : ℝ) : ℂ)‖ ≤
      |a|+|b|+|s|+|t| := by
  have hr : |a-b| ≤ |a|+|b| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le a b
  have hi : |s-t| ≤ |s|+|t| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le s t
  calc
    ‖((a-b : ℝ) : ℂ) + Complex.I * ((s-t : ℝ) : ℂ)‖ ≤
        ‖((a-b : ℝ) : ℂ)‖ + ‖Complex.I * ((s-t : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |a-b|+|s-t| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs]
    _ ≤ |a|+|b|+|s|+|t| := by linarith

theorem reconstruct_upper_difference {d : ℕ} (f g : Outcome d → ℝ) (q : Pair d) :
    reconstruct f q.val.1 q.val.2 - reconstruct g q.val.1 q.val.2 = (c d / 2 : ℝ) •
      (((((f-g) (pairOutcome q false false) -
          (f-g) (pairOutcome q false true)) : ℝ) : ℂ) +
       Complex.I * (((((f-g) (pairOutcome q true true) -
          (f-g) (pairOutcome q true false)) : ℝ) : ℂ))) := by
  simp only [reconstruct_upper, Pi.sub_apply, Complex.real_smul]
  push_cast
  ring

theorem diagonal_norm_difference {d : ℕ} (hd : 0 < d)
    (f g : Outcome d → ℝ) (i : Fin d) :
    ‖reconstruct f i i - reconstruct g i i‖ = c d * |f (.inl i)-g (.inl i)| := by
  rw [reconstruct_diag, reconstruct_diag, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (c_pos hd).le]

theorem lower_norm_difference {d : ℕ} (f g : Outcome d → ℝ) (q : Pair d) :
    ‖reconstruct f q.val.2 q.val.1 - reconstruct g q.val.2 q.val.1‖ =
      ‖reconstruct f q.val.1 q.val.2 - reconstruct g q.val.1 q.val.2‖ := by
  rw [reconstruct_lower, reconstruct_lower, ← star_sub, norm_star]

/-- Two ordered entries from one upper pair are paid for by its FOUR
actual phase outcomes, with coefficient c, not 2c. -/
theorem upper_two_norm_bound {d : ℕ} (hd : 0 < d)
    (f g : Outcome d → ℝ) (q : Pair d) :
    2 * ‖reconstruct f q.val.1 q.val.2 - reconstruct g q.val.1 q.val.2‖ ≤
      c d * ∑ s : Phase, |f (.inr (q,s))-g (.inr (q,s))| := by
  let u : Outcome d → ℝ := f-g
  let S : ℝ := |u (pairOutcome q false false)| + |u (pairOutcome q false true)| +
    |u (pairOutcome q true true)| + |u (pairOutcome q true false)|
  have hs : S = ∑ s : Phase, |f (.inr (q,s))-g (.inr (q,s))| := by
    simp [S, u, Phase, pairOutcome, Fintype.sum_prod_type]; ring
  have hb := complex_four_bound (u (pairOutcome q false false))
    (u (pairOutcome q false true)) (u (pairOutcome q true true))
    (u (pairOutcome q true false))
  have hc2 : 0 ≤ c d / 2 := div_nonneg (c_pos hd).le (by norm_num)
  rw [reconstruct_upper_difference, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]
  calc
    2 * ((c d/2) * ‖(((u (pairOutcome q false false) -
        u (pairOutcome q false true)) : ℝ) : ℂ) + Complex.I *
        (((u (pairOutcome q true true)-u (pairOutcome q true false)) : ℝ) : ℂ)‖) ≤
        2 * ((c d/2) * S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc2) (by norm_num)
    _ = c d * ∑ s : Phase, |f (.inr (q,s))-g (.inr (q,s))| := by rw [← hs]; ring

/-- GLOBAL diagonal/upper/lower l1 bound for arbitrary real data vectors. -/
theorem reconstruct_lipschitz {d : ℕ} (hd : 0 < d) (f g : Outcome d → ℝ) :
    (∑ i, ∑ j, ‖reconstruct f i j - reconstruct g i j‖) ≤
      c d * ∑ y : Outcome d, |f y-g y| := by
  have hdiag : (∑ i : Fin d, ‖reconstruct f i i-reconstruct g i i‖) =
      c d * ∑ i : Fin d, |f (.inl i)-g (.inl i)| := by
    simp_rw [diagonal_norm_difference hd]
    rw [Finset.mul_sum]
  have hpairs : (∑ q : Pair d,
      (‖reconstruct f q.val.1 q.val.2-reconstruct g q.val.1 q.val.2‖ +
       ‖reconstruct f q.val.2 q.val.1-reconstruct g q.val.2 q.val.1‖)) ≤
      c d * ∑ q : Pair d, ∑ s : Phase, |f (.inr (q,s))-g (.inr (q,s))| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    rw [lower_norm_difference, ← two_mul]
    exact upper_two_norm_bound hd f g q
  calc
    (∑ i, ∑ j, ‖reconstruct f i j-reconstruct g i j‖) =
        (∑ i, ‖reconstruct f i i-reconstruct g i i‖) +
        ∑ q : Pair d, (‖reconstruct f q.val.1 q.val.2-reconstruct g q.val.1 q.val.2‖ +
          ‖reconstruct f q.val.2 q.val.1-reconstruct g q.val.2 q.val.1‖) :=
      entry_partition _
    _ ≤ c d * (∑ i : Fin d, |f (.inl i)-g (.inl i)|) +
        c d * (∑ q : Pair d, ∑ s : Phase, |f (.inr (q,s))-g (.inr (q,s))|) :=
      add_le_add (le_of_eq hdiag) hpairs
    _ = c d * ∑ y : Outcome d, |f y-g y| := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, mul_add]

/-- Actual global reconstruction error; no reconstruction/partition/risk
premise is exposed. Positivity and trace one are not needed for this bound. -/
theorem reconstruction_error {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (f : Outcome d → ℝ) :
    (∑ i, ∑ j, ‖reconstruct f i j-X i j‖) ≤
      c d * ∑ y : Outcome d, |f y-probability X y| := by
  simpa only [reconstruct_probability hd X hX] using
    reconstruct_lipschitz hd f (probability X)

/-- The requested actual IC measurement facts for every density matrix.
No full-rank, faithfulness, source-invariance, or strictly-positive-probability
condition is added. In particular d=1 is included by hd. -/
theorem actual_density_ic {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (htr : Matrix.trace X = 1) :
    Fintype.card (Outcome d) = d*(2*d-1) ∧
    (∑ y : Outcome d, effect d y) = 1 ∧
    (∀ y : Outcome d, 0 ≤ probability X y) ∧
    (∑ y : Outcome d, probability X y) = 1 ∧
    reconstruct (probability X) = X ∧
    (∀ f : Outcome d → ℝ, (∑ i, ∑ j, ‖reconstruct f i j-X i j‖) ≤
      c d * ∑ y : Outcome d, |f y-probability X y|) := by
  exact ⟨outcome_card hd, effect_complete hd,
    probability_nonneg hd X hX, probability_sum hd X htr,
    reconstruct_probability hd X hX.isHermitian,
    reconstruction_error hd X hX.isHermitian⟩

end C126FiniteICReconstructionDraft
