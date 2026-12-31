/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Assembly.QualAssembly
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ContinuousGoodSet
public import LeanPool.LiebPermanentalDominance.Lieb.Spike.SharpNaruseSpike
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.SharpDerangement

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The certified explicit-order engine (`n ≥ 10^240`)

This file proves that no bounded-box partition violates permanental dominance at any order
`n ≥ 10^240`, given the permanent cap `log per A < 0.7 √n log n`.

The certificate is a simplification of the explicit-order engine in `paper/paper.tex` that the
derangement constant `c_eff = 0.201` makes possible. The heavy/light split is replaced by
the weighted pinching `Q ≼ (1 + ε) Q_HH ⊕ (1 + ε⁻¹) Q_LL`, which puts no heavy block into the
bulk. Two spectral bands then suffice in place of thirteen: `(τ²⁸, τ⁵⁴]`, whose light block is
bounded through its top eigenvalue, and `(τ⁵⁴, ∞)`, whose light block is bounded by its trace,
where `τ = n^{1/240}`.

## Main results

* `CertifiedEngine.twoBand_decomposition`: the two-band decomposition for general thresholds
  `B ≤ B₂`, weight `ε` and heavy-set size `M`.
* `CertifiedEngine.decouple_step`: weighted Gram decoupling with the sharp derangement bound
  on the bulk and a spike bound with any constant `C_sp`.
* `CertifiedEngine.giant_trace_mul_le_0423`, `CertifiedEngine.bulk_sum_le`: the spectral sums.
* `no_boundedBox_violation_0423`: the main theorem of this file, with `log I_λ(A) < 0.85 log per A`.
-/

open Finset Matrix
open scoped ComplexOrder

public section

namespace Lieb

namespace CertifiedEngine

open QualAssembly

/-! ### Matrix helpers -/

section MatrixHelpers

variable {n : ℕ}

/-- Cauchy–Schwarz for a Gram entry: `‖∑_r q_ir bar(q)_lr‖² ≤ (∑_r ‖q_ir‖²)(∑_r ‖q_lr‖²)`. -/
theorem norm_sq_gram_le {k : ℕ} (q : Fin n → Fin k → ℂ) (i l : Fin n) :
    ‖∑ r, q i r * star (q l r)‖ ^ 2 ≤ (∑ r, ‖q i r‖ ^ 2) * (∑ r, ‖q l r‖ ^ 2) := by
  have h1 : ‖∑ r, q i r * star (q l r)‖ ≤ ∑ r, ‖q i r‖ * ‖q l r‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [norm_mul, norm_star]
  calc ‖∑ r, q i r * star (q l r)‖ ^ 2 ≤ (∑ r, ‖q i r‖ * ‖q l r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem gram_diag_re {k : ℕ} (q : Fin n → Fin k → ℂ) (i : Fin n) :
    (∑ r, q i r * star (q i r)).re = ∑ r, ‖q i r‖ ^ 2 := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The entries of a PSD matrix satisfy `‖Q_il‖² ≤ Q_ii Q_ll`. -/
theorem norm_sq_apply_le_of_posSemidef {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (i l : Fin n) : ‖Q i l‖ ^ 2 ≤ (Q i i).re * (Q l l).re := by
  obtain ⟨U, hU⟩ := exists_gram_of_rank_le hQ (Matrix.rank_le_width Q)
  have he : ∀ a b, Q a b = ∑ r, U a r * star (U b r) := fun a b => by
    rw [hU, Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  have h1 := gram_diag_re (fun a r => U a r) i
  have h2 := gram_diag_re (fun a r => U a r) l
  have h3 := norm_sq_gram_le (fun a r => U a r) i l
  rw [he i l, he i i, he l l, h1, h2]
  exact h3

/-- Frobenius bound `‖Q_LL‖_F² ≤ (tr Q_LL)²` for a PSD `Q`. -/
theorem frob_blockRestrict_le_sq {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (L : Finset (Fin n)) :
    ∑ i, ∑ j, ‖blockRestrict L Q i j‖ ^ 2 ≤ (∑ j ∈ L, (Q j j).re) ^ 2 := by
  classical
  set f : Fin n → ℝ := fun i => if i ∈ L then (Q i i).re else 0 with hf
  have hentry : ∀ i j, ‖blockRestrict L Q i j‖ ^ 2 ≤ f i * f j := by
    intro i j
    simp only [blockRestrict_apply, hf]
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [hi, hj, norm_sq_apply_le_of_posSemidef hQ]
  have hsum : ∑ j ∈ L, (Q j j).re = ∑ j, f j := by
    rw [hf, Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ i, ∑ j, ‖blockRestrict L Q i j‖ ^ 2 ≤ ∑ i, ∑ j, f i * f j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ j ∈ L, (Q j j).re) ^ 2 := by rw [hsum, sq, Finset.sum_mul_sum]

/-- Frobenius bound `‖Q_LL‖_F² ≤ b tr Q_LL` for `0 ≼ Q ≼ b I`. -/
theorem frob_blockRestrict_le_op {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) {b : ℝ}
    (hb : ((b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef) (L : Finset (Fin n)) :
    ∑ i, ∑ j, ‖blockRestrict L Q i j‖ ^ 2 ≤ b * ∑ j ∈ L, (Q j j).re := by
  classical
  have h2 : ∀ j, ∑ i, ‖blockRestrict L Q i j‖ ^ 2 ≤ if j ∈ L then b * (Q j j).re else 0 := by
    intro j
    by_cases hj : j ∈ L
    · simp only [hj, ↓reduceIte]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_norm_sq_col_le hQ hb j)
      simp only [blockRestrict_apply]
      split_ifs <;> simp
    · simp only [hj, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      simp [hj]
  calc ∑ i, ∑ j, ‖blockRestrict L Q i j‖ ^ 2
      = ∑ j, ∑ i, ‖blockRestrict L Q i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, if j ∈ L then b * (Q j j).re else 0 := Finset.sum_le_sum fun j _ => h2 j
    _ = b * ∑ j ∈ L, (Q j j).re := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- The weighted pinching inequality `Q ≼ (1 + ε) Q_HH ⊕ (1 + ε⁻¹) Q_LL`. -/
theorem posSemidef_weighted_pinch {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (H : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    (((1 + ε : ℝ) : ℂ) • blockRestrict H Q + ((1 + 1 / ε : ℝ) : ℂ) • blockRestrict Hᶜ Q -
      Q).PosSemidef := by
  classical
  set r := Real.sqrt ε with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε
  have hrr : (r : ℂ) * (r : ℂ) = (ε : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε.le]
  have hrr' : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = ((1 / ε : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hε.le, one_div]
  have hrr'' : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne', Complex.ofReal_one]
  let d : Fin n → ℂ := fun i => if i ∈ H then (r : ℂ) else -((r⁻¹ : ℝ) : ℂ)
  have hEq : ((1 + ε : ℝ) : ℂ) • blockRestrict H Q + ((1 + 1 / ε : ℝ) : ℂ) • blockRestrict Hᶜ Q -
      Q = (Matrix.diagonal d)ᴴ * Q * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      blockRestrict_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply, Finset.mem_compl, d]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
      simp only [hi, hj, and_self, and_false, false_and, not_true_eq_false, not_false_eq_true,
        ↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal]
    · push_cast
      linear_combination (-(Q i j)) * hrr
    · push_cast
      push_cast at hrr''
      linear_combination (Q i j) * hrr''
    · push_cast
      push_cast at hrr''
      linear_combination (Q i j) * hrr''
    · push_cast
      push_cast at hrr'
      linear_combination (-(Q i j)) * hrr'
  rw [hEq]
  exact hQ.conjTranspose_mul_mul_same _

/-- The heavy set of a Gram-dominated block: the `M` largest diagonal entries, outside of which the
diagonal mass obeys the layer-cake bound. -/
theorem exists_heavy_set_layerCake {k M : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef)
    {V : Matrix (Fin n) (Fin k) ℂ} (hQV : Q = V * Vᴴ) (hP : 0 < Real.log A.permanent.re)
    (hM1 : 1 ≤ M) (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n) :
    ∃ H : Finset (Fin n), H.card = M ∧
      ∑ i ∈ Hᶜ, (Q i i).re ≤ Real.exp Real.eulerMascheroniConstant * k *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) := by
  classical
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -(Q i i).re) with hσdef
  have hmono := Tuple.monotone_sort (fun i => -(Q i i).re)
  have hanti : Antitone fun m => (Q (σ m) (σ m)).re := by
    have := hmono.neg
    simpa [Function.comp_def] using this
  set H := (Finset.Iio (⟨M, hMn⟩ : Fin n)).map σ.toEmbedding with hH
  have hmem : ∀ m : Fin n, σ m ∈ H ↔ (m : ℕ) < M := by
    intro m
    have h := Finset.mem_map' σ.toEmbedding (a := m) (s := Finset.Iio (⟨M, hMn⟩ : Fin n))
    rw [Equiv.toEmbedding_apply] at h
    rw [hH, h, Finset.mem_Iio, Fin.lt_def]
  refine ⟨H, by rw [hH, Finset.card_map, Fin.card_Iio], ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have hQ0 : ∀ i, Q i i = 0 := fun i => by
      rw [hQV, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ => Fin.elim0 r
    simp [hQ0]
  · have h2 := layerCake_light_tail_le_0431_of_gram hA hdiag hAQ hQV hk σ hanti hP hM1 hPM hMn
    refine le_trans (le_of_eq ?_) h2
    have e1 : ∑ i ∈ Hᶜ, (Q i i).re = ∑ i, if i ∈ Hᶜ then (Q i i).re else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e1, ← Equiv.sum_comp σ (fun i => if i ∈ Hᶜ then (Q i i).re else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mem_compl, hmem, not_lt]

/-- `card {j | c j ≠ 0} * b ≤ ∑ c` when every nonzero `c j` is at least `b` and `c ≥ 0`. -/
theorem card_support_mul_le_sum {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j) {b : ℝ}
    (hb : ∀ j, c j ≠ 0 → b ≤ c j) : (Fintype.card {j // c j ≠ 0} : ℝ) * b ≤ ∑ j, c j := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · simpa using hb j h
  · exact hc j

/-- A Gram factor of `U diag(c) Uᴴ` whose width `k` is the size of the support of `c`, so that
`k b ≤ ∑ c` whenever every nonzero `c j` is at least `b`. -/
theorem exists_specMat_gram (U : Matrix (Fin n) (Fin n) ℂ) {c : Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) :
    ∃ (k : ℕ) (V : Matrix (Fin n) (Fin k) ℂ), specMat U c = V * Vᴴ ∧
      ∀ b : ℝ, (∀ j, c j ≠ 0 → b ≤ c j) → (k : ℝ) * b ≤ ∑ j, c j := by
  classical
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support
    (fun i j => ((√(c j) : ℝ) : ℂ) * U i j) (fun j => c j ≠ 0)
    (fun i j hj => by
      simp only [not_not] at hj
      simp [hj])
  refine ⟨_, Matrix.of q, ?_, fun b hb => card_support_mul_le_sum hc hb⟩
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← hq i l]
  exact specMat_gram U hc i l

theorem trace_specMat_re (U : Matrix (Fin n) (Fin n) ℂ) (hU' : Uᴴ * U = 1) (c : Fin n → ℝ) :
    ∑ i, (specMat U c i i).re = ∑ j, c j := by
  have h := congrArg Complex.re (specMat_trace U hU' c)
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.ofReal_re] at h
  exact h

theorem norm_add_add_sq_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le x y])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

theorem sum_norm_sq_smul (b : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖((b : ℂ) • X) i j‖ ^ 2 = b ^ 2 * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

end MatrixHelpers

/-! ### The two-band decomposition -/

section Decomposition

variable {n : ℕ}

private theorem two_band_weighted_gram {k₁ k₂ : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℂ}
    {V₁ : Matrix (Fin n) (Fin k₁) ℂ} {V₂ : Matrix (Fin n) (Fin k₂) ℂ}
    (hV₁ : Q₁ = V₁ * V₁ᴴ) (hV₂ : Q₂ = V₂ * V₂ᴴ)
    (H₁ H₂ : Finset (Fin n)) {s ε : ℝ} (hsaR : s ^ 2 = 1 + ε) :
    let a := 1 + ε
    ∃ q : Fin n → Fin (k₁ + k₂) → ℂ, ∀ i l,
      ((a : ℂ) • (blockRestrict H₁ Q₁ + blockRestrict H₂ Q₂)) i l =
        ∑ r, q i r * star (q l r) := by
  intro a
  let Qtot := (a : ℂ) • (blockRestrict H₁ Q₁ + blockRestrict H₂ Q₂)
  have hsa : (s : ℂ) * (s : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hsaR]
  set qq : Fin n → (Fin k₁ ⊕ Fin k₂) → ℂ := fun i x =>
    Sum.elim (fun r => (s : ℂ) * (if i ∈ H₁ then V₁ i r else 0))
      (fun r => (s : ℂ) * (if i ∈ H₂ then V₂ i r else 0)) x with hqq
  set q : Fin n → Fin (k₁ + k₂) → ℂ := fun i r => qq i (finSumFinEquiv.symm r) with hq
  have hgram_block : ∀ (H : Finset (Fin n)) {k : ℕ} (V : Matrix (Fin n) (Fin k) ℂ) (i l : Fin n),
      ∑ r, (s : ℂ) * (if i ∈ H then V i r else 0) * star ((s : ℂ) * (if l ∈ H then V l r else 0)) =
        (a : ℂ) * blockRestrict H (V * Vᴴ) i l := by
    intro H k V i l
    have hss : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
    simp only [blockRestrict_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', hss]
    by_cases hi : i ∈ H <;> by_cases hl : l ∈ H
    · simp only [hi, hl, and_self, ↓reduceIte, Finset.mul_sum, ← hsa]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    · simp [hi, hl]
    · simp [hi, hl]
    · simp [hi, hl]
  have hgram : ∀ i l, Qtot i l = ∑ r, q i r * star (q l r) := by
    intro i l
    have e1 : ∑ r, q i r * star (q l r) = ∑ x, qq i x * star (qq l x) :=
      Equiv.sum_comp finSumFinEquiv.symm (fun x => qq i x * star (qq l x))
    rw [e1, Fintype.sum_sum_type]
    simp only [hqq, Sum.elim_inl, Sum.elim_inr]
    rw [hgram_block H₁ V₁ i l, hgram_block H₂ V₂ i l, ← hV₁, ← hV₂]
    simp only [Qtot, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  exact ⟨q, hgram⟩

private theorem gram_prefix_sqrt_bound {A Qg Qh : Matrix (Fin n) (Fin n) ℂ}
    {kg : ℕ} {Vg : Matrix (Fin n) (Fin kg) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hAQg : (A - Qg).PosSemidef)
    (hVg : Qg = Vg * Vgᴴ) (hQh_psd : Qh.PosSemidef)
    (H : Finset (Fin n)) (hMtot1 : 1 ≤ H.card) {u_cut T : ℝ}
    (hP : 0 < Real.log A.permanent.re) (hu : 6 < u_cut) (huP : u_cut ≤ Real.log A.permanent.re)
    (hQh_tr : ∑ i, (Qh i i).re ≤ T) (hQh_le : ∀ i, (Qh i i).re ≤ (Qg i i).re)
    (hQh_support : ∀ i, (Qh i i).re ≠ 0 → i ∈ H) :
    let P := Real.log A.permanent.re
    let M_tot := H.card
    ∑ i, √((Qh i i).re) ≤ √(P / u_cut * T) + √(Real.exp (1 + Real.eulerMascheroniConstant) * kg) *
        (√(u_cut / P) * Real.exp (u_cut / 2) + √(P / 2) *
          (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
            2 * Real.exp 3 * √(2 * (M_tot : ℝ) / P))) := by
  intro P M_tot
  set RHS := √(P / u_cut * T) + √(Real.exp (1 + Real.eulerMascheroniConstant) * kg) *
          (√(u_cut / P) * Real.exp (u_cut / 2) +
            √(P / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * √(2 * (M_tot : ℝ) / P))) with hRHS
  have hRHS0 : 0 ≤ RHS := by
    have h32 : 0 ≤ (u_cut / 2) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have h1 : 0 ≤ 2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) h32
    have h2 : 0 ≤ 2 * Real.exp 3 * √(2 * (M_tot : ℝ) / P) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ √(u_cut / P) * Real.exp (u_cut / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    rw [hRHS]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg h3 (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg h1 h2))))
  have hsqrt : ∑ i, √((Qh i i).re) ≤ RHS := by
    rcases Nat.eq_zero_or_pos kg with hk0 | hk
    · have hQg0 : ∀ i, Qg i i = 0 := fun i => by
        rw [hVg, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ => Fin.elim0 (hk0 ▸ r)
      have hQh0 : ∀ i, (Qh i i).re = 0 := fun i => by
        have hle := hQh_le i
        rw [hQg0 i, Complex.zero_re] at hle
        exact le_antisymm hle (posSemidef_diag_re_nonneg hQh_psd i)
      simp only [hQh0, Real.sqrt_zero, Finset.sum_const_zero]
      exact hRHS0
    · have h := unified_prefix_sqrt_sum_le_0423_of_gram hA hdiag hAQg hVg hQh_psd
        hQh_le hQh_support
        rfl hMtot1 hP hu huP
      refine h.trans ?_
      have htr : Qh.trace.re ≤ T := by
        rw [Matrix.trace, Complex.re_sum]
        exact hQh_tr
      have : √(P / u_cut * Qh.trace.re) ≤ √(P / u_cut * T) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htr (by positivity))
      rw [hRHS]
      linarith
  exact hsqrt

private theorem two_band_light_diagonal_excess
    {A₀ Q₁ Q₂ : Matrix (Fin n) (Fin n) ℂ} {H₁ H₂ : Finset (Fin n)} {b : ℝ}
    (hb0 : 0 ≤ b) (hdiag_re : ∀ i, (A₀ i i).re + (Q₁ i i).re + (Q₂ i i).re = 1)
    (hQ₁d : ∀ i, 0 ≤ (Q₁ i i).re) (hQ₂d : ∀ i, 0 ≤ (Q₂ i i).re) :
    let Ptot := A₀ + (b : ℂ) • blockRestrict H₁ᶜ Q₁ + (b : ℂ) • blockRestrict H₂ᶜ Q₂
    let TL₁ := ∑ i ∈ H₁ᶜ, (Q₁ i i).re
    let TL₂ := ∑ i ∈ H₂ᶜ, (Q₂ i i).re
    ∑ i, max ((Ptot i i).re - 1) 0 ≤ b * (TL₁ + TL₂) := by
  intro Ptot TL₁ TL₂
  have hPtot_ii : ∀ i, (Ptot i i).re = (A₀ i i).re +
      b * ((if i ∈ H₁ᶜ then (Q₁ i i).re else 0) + (if i ∈ H₂ᶜ then (Q₂ i i).re else 0)) := by
    intro i
    have e : Ptot i i = A₀ i i + (b : ℂ) * blockRestrict H₁ᶜ Q₁ i i +
        (b : ℂ) * blockRestrict H₂ᶜ Q₂ i i := rfl
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      blockRestrict_apply, blockRestrict_apply, mul_add]
    by_cases h1 : i ∈ H₁ᶜ <;> by_cases h2 : i ∈ H₂ᶜ
    · simp only [h1, h2, and_self, ↓reduceIte]; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hexcess : ∑ i, max ((Ptot i i).re - 1) 0 ≤ b * (TL₁ + TL₂) := by
    have hpt : ∀ i, max ((Ptot i i).re - 1) 0 ≤
        b * ((if i ∈ H₁ᶜ then (Q₁ i i).re else 0) + (if i ∈ H₂ᶜ then (Q₂ i i).re else 0)) := by
      intro i
      have h1 := hdiag_re i
      have h0 : 0 ≤ (if i ∈ H₁ᶜ then (Q₁ i i).re else 0) +
          (if i ∈ H₂ᶜ then (Q₂ i i).re else 0) := by
        have := hQ₁d i
        have := hQ₂d i
        split_ifs <;> linarith
      refine max_le ?_ (mul_nonneg hb0 h0)
      rw [hPtot_ii]
      linarith [hQ₁d i, hQ₂d i]
    calc ∑ i, max ((Ptot i i).re - 1) 0
        ≤ ∑ i, b * ((if i ∈ H₁ᶜ then (Q₁ i i).re else 0) +
          (if i ∈ H₂ᶜ then (Q₂ i i).re else 0)) := Finset.sum_le_sum fun i _ => hpt i
      _ = b * (TL₁ + TL₂) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.univ_inter]
  exact hexcess

private theorem two_band_light_frob {U Q₁ Q₂ : Matrix (Fin n) (Fin n) ℂ} {B₂ : ℝ}
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hQ₁psd : Q₁.PosSemidef) (hQ₂psd : Q₂.PosSemidef)
    (hQ₁op : ((B₂ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q₁).PosSemidef)
    (H₁ H₂ : Finset (Fin n)) (c₀ : Fin n → ℝ) (b : ℝ) :
    let A₀ := specMat U c₀
    let Ptot := A₀ + (b : ℂ) • blockRestrict H₁ᶜ Q₁ + (b : ℂ) • blockRestrict H₂ᶜ Q₂
    let TL₁ := ∑ i ∈ H₁ᶜ, (Q₁ i i).re
    let TL₂ := ∑ i ∈ H₂ᶜ, (Q₂ i i).re
    ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
      3 * ∑ j, (c₀ j - 1) ^ 2 + 3 * b ^ 2 * (B₂ * TL₁ + TL₂ ^ 2) := by
  intro A₀ Ptot TL₁ TL₂
  obtain ⟨X, hX⟩ : ∃ X, X = A₀ - 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (b : ℂ) • blockRestrict H₁ᶜ Q₁ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (b : ℂ) • blockRestrict H₂ᶜ Q₂ := ⟨_, rfl⟩
  have hXf : ∑ i, ∑ j, ‖X i j‖ ^ 2 = ∑ j, (c₀ j - 1) ^ 2 := by
    have h1 : X = specMat U (c₀ - fun _ => (1 : ℝ)) := by
      rw [hX, specMat_sub, specMat_const U hU 1, Complex.ofReal_one, one_smul]
    rw [h1, specMat_frob U hU']
    rfl
  have hYf : ∑ i, ∑ j, ‖Y i j‖ ^ 2 ≤ b ^ 2 * (B₂ * TL₁) := by
    rw [hY, sum_norm_sq_smul]
    exact mul_le_mul_of_nonneg_left (frob_blockRestrict_le_op hQ₁psd hQ₁op _) (sq_nonneg b)
  have hZf : ∑ i, ∑ j, ‖Z i j‖ ^ 2 ≤ b ^ 2 * TL₂ ^ 2 := by
    rw [hZ, sum_norm_sq_smul]
    exact mul_le_mul_of_nonneg_left (frob_blockRestrict_le_sq hQ₂psd _) (sq_nonneg b)
  have hentry : ∀ i j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
      3 * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2 + ‖Z i j‖ ^ 2) := by
    intro i j
    split_ifs with hij
    · positivity
    · have he : Ptot i j = X i j + Y i j + Z i j := by
        have e : Ptot i j = A₀ i j + ((b : ℂ) • blockRestrict H₁ᶜ Q₁) i j +
            ((b : ℂ) • blockRestrict H₂ᶜ Q₂) i j := rfl
        rw [e, hX, hY, hZ, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
      rw [he]
      exact norm_add_add_sq_le _ _ _
  calc ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2)
      ≤ ∑ i, ∑ j, 3 * (‖X i j‖ ^ 2 + ‖Y i j‖ ^ 2 + ‖Z i j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = 3 * (∑ i, ∑ j, ‖X i j‖ ^ 2 + ∑ i, ∑ j, ‖Y i j‖ ^ 2 + ∑ i, ∑ j, ‖Z i j‖ ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
        rw [hXf]
        nlinarith [hYf, hZf]

/-- **Two-band decomposition with weighted pinching.** Let `A` be a PSD correlation matrix with
eigenvalues `α_j`, and let `0 < B ≤ B₂`. Split the giant spectrum `α_j > B` into the bands
`(B, B₂]` and `(B₂, ∞)`, cut each band along a heavy set of size `M` (the layer-cake bound
controls the light diagonal mass `TL`), and dominate each band by
`(1 + ε) Q_HH ⊕ (1 + ε⁻¹) Q_LL`. The heavy parts form the spike `Qtot` (a Gram matrix of width
`k₁ + k₂`), and the bulk with the light parts forms `Ptot`. With `T = ∑_{α_j > B} α_j` and
`s² = 1 + ε`, this records every bound used by the certification. -/
theorem twoBand_decomposition {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {B B₂ ε s u_cut : ℝ} (hB : 0 < B) (hBB : B ≤ B₂) (hε : 0 < ε)
    (hs0 : 0 ≤ s) (hs : s ^ 2 = 1 + ε) (hu : 6 < u_cut)
    (huP : u_cut ≤ Real.log A.permanent.re) {M : ℕ} (hM1 : 1 ≤ M)
    (hPM : Real.log A.permanent.re ≤ M) (hMn : M < n) :
    ∃ (k₁ k₂ kg M_tot : ℕ) (Ptot Qtot : Matrix (Fin n) (Fin n) ℂ)
      (q : Fin n → Fin (k₁ + k₂) → ℂ) (TL₁ TL₂ : ℝ),
      Ptot.PosSemidef ∧ (Ptot + Qtot - A).PosSemidef ∧
      (∀ i j, Qtot i j = ∑ r, q i r * star (q j r)) ∧
      (kg : ℝ) * B ≤ ∑ j, cut B (hA.isHermitian.eigenvalues j) ∧
      (k₁ : ℝ) * B ≤ ∑ j, cut B (hA.isHermitian.eigenvalues j) ∧
      (k₂ : ℝ) * B₂ ≤ ∑ j, cut B (hA.isHermitian.eigenvalues j) ∧
      M_tot ≤ 2 * M ∧
      ∑ i, (Qtot i i).re ≤ s ^ 2 * ∑ j, cut B (hA.isHermitian.eigenvalues j) ∧
      ∑ i, √((Qtot i i).re) ≤ s * (√(Real.log A.permanent.re / u_cut *
          ∑ j, cut B (hA.isHermitian.eigenvalues j)) +
        √(Real.exp (1 + Real.eulerMascheroniConstant) * kg) *
          (√(u_cut / Real.log A.permanent.re) * Real.exp (u_cut / 2) +
            √(Real.log A.permanent.re / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * √(2 * (M_tot : ℝ) / Real.log A.permanent.re)))) ∧
      0 ≤ TL₁ ∧ 0 ≤ TL₂ ∧
      TL₁ ≤ Real.exp Real.eulerMascheroniConstant * k₁ *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) ∧
      TL₂ ≤ Real.exp Real.eulerMascheroniConstant * k₂ *
        (Real.log ((n : ℝ) / M) + 3 + Real.log A.permanent.re / M) ∧
      ∑ i, max ((Ptot i i).re - 1) 0 ≤ (1 + 1 / ε) * (TL₁ + TL₂) ∧
      ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
        3 * ∑ j, (hA.isHermitian.eigenvalues j - cut B (hA.isHermitian.eigenvalues j) - 1) ^ 2 +
          3 * (1 + 1 / ε) ^ 2 * (B₂ * TL₁ + TL₂ ^ 2) := by
  classical
  set P := Real.log A.permanent.re with hPdef
  have hP : 0 < P := by linarith
  set ev := hA.isHermitian.eigenvalues with hev
  set U : Matrix (Fin n) (Fin n) ℂ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hUdef
  have hU : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
  have hU' : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  have hAspec : A = specMat U ev := by
    rw [specMat_eq]
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [Matrix.star_eq_conjTranspose]
    rfl
  have hev0 : ∀ j, 0 ≤ ev j := fun j => hA.eigenvalues_nonneg j
  set T := ∑ j, cut B (ev j) with hT
  -- the weights
  set c₁ : Fin n → ℝ := fun j => cut B (ev j) - cut B₂ (ev j) with hc₁
  set c₂ : Fin n → ℝ := fun j => cut B₂ (ev j) with hc₂
  set c₀ : Fin n → ℝ := fun j => ev j - cut B (ev j) with hc₀
  set cg : Fin n → ℝ := fun j => cut B (ev j) with hcg
  have hc₁p : ∀ j, 0 ≤ c₁ j ∧ c₁ j ≤ ev j ∧ c₁ j ≤ B₂ ∧ (c₁ j ≠ 0 → B ≤ c₁ j) := fun j =>
    band_props hB.le hBB (hev0 j)
  have hc₂0 : ∀ j, 0 ≤ c₂ j := fun j => cut_nonneg (hev0 j)
  have hc₂B : ∀ j, c₂ j ≠ 0 → B₂ ≤ c₂ j := fun j h => by
    simp only [hc₂, cut] at h ⊢
    split_ifs at h ⊢ with h1
    · exact h1.le
    · exact absurd rfl h
  have hcg0 : ∀ j, 0 ≤ cg j := fun j => cut_nonneg (hev0 j)
  have hcgB : ∀ j, cg j ≠ 0 → B ≤ cg j := fun j h => by
    simp only [hcg, cut] at h ⊢
    split_ifs at h ⊢ with h1
    · exact h1.le
    · exact absurd rfl h
  have hc₀0 : ∀ j, 0 ≤ c₀ j := fun j => sub_nonneg.2 (cut_le_self (hev0 j))
  have hc₁₂ : ∀ j, c₁ j + c₂ j = cg j := fun j => by simp only [hc₁, hc₂, hcg]; ring
  have hsum₁ : ∑ j, c₁ j ≤ T := Finset.sum_le_sum fun j _ => by
    have h : c₁ j + c₂ j = cut B (ev j) := hc₁₂ j
    linarith [hc₂0 j]
  have hsum₂ : ∑ j, c₂ j ≤ T := Finset.sum_le_sum fun j _ => by
    have h : c₁ j + c₂ j = cut B (ev j) := hc₁₂ j
    linarith [(hc₁p j).1]
  have hsum₁₂ : ∑ j, c₁ j + ∑ j, c₂ j = T := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hc₁₂ j
  -- the matrices
  set A₀ := specMat U c₀ with hA₀
  set Q₁ := specMat U c₁ with hQ₁
  set Q₂ := specMat U c₂ with hQ₂
  set Qg := specMat U cg with hQg
  have hAdec : A = A₀ + Q₁ + Q₂ := by
    rw [hAspec, hA₀, hQ₁, hQ₂, ← specMat_add, ← specMat_add]
    congr 1
    funext j
    simp only [Pi.add_apply, hc₀, hc₁, hc₂]
    ring
  have hQgdec : Qg = Q₁ + Q₂ := by
    rw [hQg, hQ₁, hQ₂, ← specMat_add]
    congr 1
    funext j
    exact (hc₁₂ j).symm
  have hA₀psd : A₀.PosSemidef := specMat_posSemidef U hc₀0
  have hQ₁psd : Q₁.PosSemidef := specMat_posSemidef U fun j => (hc₁p j).1
  have hQ₂psd : Q₂.PosSemidef := specMat_posSemidef U hc₂0
  have hAQ₁ : (A - Q₁).PosSemidef := by
    rw [hAspec]; exact specMat_sub_posSemidef U fun j => (hc₁p j).2.1
  have hAQ₂ : (A - Q₂).PosSemidef := by
    rw [hAspec]; exact specMat_sub_posSemidef U fun j => cut_le_self (hev0 j)
  have hAQg : (A - Qg).PosSemidef := by
    rw [hAspec]; exact specMat_sub_posSemidef U fun j => cut_le_self (hev0 j)
  have hQ₁op : ((B₂ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q₁).PosSemidef := by
    rw [← specMat_const U hU]
    exact specMat_sub_posSemidef U fun j => (hc₁p j).2.2.1
  have hdiag_re : ∀ i, (A₀ i i).re + (Q₁ i i).re + (Q₂ i i).re = 1 := fun i => by
    have h := congrArg Complex.re (hdiag i)
    rw [hAdec, Matrix.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_re,
      Complex.one_re] at h
    exact h
  have hQ₁d : ∀ i, 0 ≤ (Q₁ i i).re := fun i => posSemidef_diag_re_nonneg hQ₁psd i
  have hQ₂d : ∀ i, 0 ≤ (Q₂ i i).re := fun i => posSemidef_diag_re_nonneg hQ₂psd i
  have hA₀d : ∀ i, 0 ≤ (A₀ i i).re := fun i => posSemidef_diag_re_nonneg hA₀psd i
  -- Gram factors
  obtain ⟨k₁, V₁, hV₁, hk₁c⟩ := exists_specMat_gram U (fun j => (hc₁p j).1)
  obtain ⟨k₂, V₂, hV₂, hk₂c⟩ := exists_specMat_gram U hc₂0
  obtain ⟨kg, Vg, hVg, hkgc⟩ := exists_specMat_gram U hcg0
  rw [← hQ₁] at hV₁
  rw [← hQ₂] at hV₂
  rw [← hQg] at hVg
  have hk₁B : (k₁ : ℝ) * B ≤ T := (hk₁c B fun j h => (hc₁p j).2.2.2 h).trans hsum₁
  have hk₂B : (k₂ : ℝ) * B₂ ≤ T := (hk₂c B₂ hc₂B).trans hsum₂
  have hkgB : (kg : ℝ) * B ≤ T := hkgc B hcgB
  -- heavy sets
  obtain ⟨H₁, hH₁c, hTL₁⟩ := exists_heavy_set_layerCake hA hdiag hAQ₁ hV₁ hP hM1 hPM hMn
  obtain ⟨H₂, hH₂c, hTL₂⟩ := exists_heavy_set_layerCake hA hdiag hAQ₂ hV₂ hP hM1 hPM hMn
  set TL₁ := ∑ i ∈ H₁ᶜ, (Q₁ i i).re with hTL₁def
  set TL₂ := ∑ i ∈ H₂ᶜ, (Q₂ i i).re with hTL₂def
  have hTL₁0 : 0 ≤ TL₁ := Finset.sum_nonneg fun i _ => hQ₁d i
  have hTL₂0 : 0 ≤ TL₂ := Finset.sum_nonneg fun i _ => hQ₂d i
  -- the split
  set a : ℝ := 1 + ε with ha
  set b : ℝ := 1 + 1 / ε with hb
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  set Qh := blockRestrict H₁ Q₁ + blockRestrict H₂ Q₂ with hQh
  set Qtot := (a : ℂ) • Qh with hQtot
  set Ptot := A₀ + (b : ℂ) • blockRestrict H₁ᶜ Q₁ + (b : ℂ) • blockRestrict H₂ᶜ Q₂ with hPtot
  have hcb : (0 : ℂ) ≤ (b : ℂ) := Complex.zero_le_real.2 hb0
  have hPtot_psd : Ptot.PosSemidef :=
    (hA₀psd.add ((posSemidef_blockRestrict hQ₁psd _).smul hcb)).add
      ((posSemidef_blockRestrict hQ₂psd _).smul hcb)
  have hQh_psd : Qh.PosSemidef :=
    (posSemidef_blockRestrict hQ₁psd _).add (posSemidef_blockRestrict hQ₂psd _)
  have hdom : (Ptot + Qtot - A).PosSemidef := by
    have h : Ptot + Qtot - A =
        ((a : ℂ) • blockRestrict H₁ Q₁ + (b : ℂ) • blockRestrict H₁ᶜ Q₁ - Q₁) +
          ((a : ℂ) • blockRestrict H₂ Q₂ + (b : ℂ) • blockRestrict H₂ᶜ Q₂ - Q₂) := by
      rw [hPtot, hQtot, hQh, hAdec, smul_add]
      abel
    rw [h]
    exact (posSemidef_weighted_pinch hQ₁psd H₁ hε).add (posSemidef_weighted_pinch hQ₂psd H₂ hε)
  obtain ⟨q, hgram⟩ := two_band_weighted_gram hV₁ hV₂ H₁ H₂ hs
  -- diagonal entries of the spike
  have hQh_ii : ∀ i, (Qh i i).re =
      (if i ∈ H₁ then (Q₁ i i).re else 0) + (if i ∈ H₂ then (Q₂ i i).re else 0) := by
    intro i
    simp only [hQh, Matrix.add_apply, blockRestrict_apply, and_self, Complex.add_re]
    split_ifs <;> simp
  have hQh_le : ∀ i, (Qh i i).re ≤ (Q₁ i i).re + (Q₂ i i).re := fun i => by
    rw [hQh_ii]
    have := hQ₁d i
    have := hQ₂d i
    split_ifs <;> linarith
  have hQtot_ii : ∀ i, (Qtot i i).re = a * (Qh i i).re := fun i => by
    simp only [hQtot, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hQh_tr : ∑ i, (Qh i i).re ≤ T := by
    calc ∑ i, (Qh i i).re ≤ ∑ i, ((Q₁ i i).re + (Q₂ i i).re) :=
          Finset.sum_le_sum fun i _ => hQh_le i
      _ = T := by
          rw [Finset.sum_add_distrib, hQ₁, hQ₂, trace_specMat_re U hU', trace_specMat_re U hU',
            hsum₁₂]
  -- the unified prefix bound
  set M_tot := (H₁ ∪ H₂).card with hMtot
  have hMtot2 : M_tot ≤ 2 * M := by
    have := Finset.card_union_le H₁ H₂
    omega
  have hMtot1 : 1 ≤ M_tot := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := H₁) (s₂ := H₂))
    omega
  have hsqrt := gram_prefix_sqrt_bound hA hdiag hAQg hVg hQh_psd (H₁ ∪ H₂) hMtot1
    hP hu huP hQh_tr (fun i => by
      rw [hQgdec, Matrix.add_apply, Complex.add_re]
      exact hQh_le i) (fun i hi => by
        rw [Finset.mem_union]
        by_contra hn
        push Not at hn
        apply hi
        rw [hQh_ii]
        simp [hn.1, hn.2])
  have hexcess := two_band_light_diagonal_excess (H₁ := H₁) (H₂ := H₂)
    hb0 hdiag_re hQ₁d hQ₂d
  refine ⟨k₁, k₂, kg, M_tot, Ptot, Qtot, q, TL₁, TL₂, hPtot_psd, hdom, hgram, hkgB, hk₁B, hk₂B,
    hMtot2, ?_, ?_, hTL₁0, hTL₂0, hTL₁, hTL₂, hexcess, two_band_light_frob hU hU' hQ₁psd hQ₂psd
      hQ₁op H₁ H₂ c₀ b⟩
  · calc ∑ i, (Qtot i i).re = a * ∑ i, (Qh i i).re := by
          simp only [hQtot_ii, Finset.mul_sum]
      _ ≤ s ^ 2 * T := by rw [hs]; exact mul_le_mul_of_nonneg_left hQh_tr ha0
  · calc ∑ i, √((Qtot i i).re) = s * ∑ i, √((Qh i i).re) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hQtot_ii, ← hs, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hs0

end Decomposition

/-! ### The decoupling step -/

section Decouple

variable {n : ℕ}

/-- **The decoupling step** (weighted Gram decoupling with `θ_i = q_i^{-1/2}`, the sharp
derangement bound on every principal block of the bulk, and a spike bound with constant
`C_sp`). If
`A ≼ Ptot + Qtot` with `Qtot` a Gram matrix of width `k`, `1000 k λ₁ ≤ n`, and the off-diagonal
Frobenius mass `F2` of `Ptot` satisfies `√F2 ≤ 0.201 (0.999 n)^{1/3}`, then
`log I_λ(A) ≤ ∑ (√q_i + (Ptot_ii - 1)₊) + 75 F2 / √(0.999 n) + C_sp (∑ q_i + ∑ √q_i)`. -/
theorem decouple_step (hn : 10 ^ 20 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (p : Nat.Partition n)
    (hrow : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt n)
    {C_sp : ℝ} (hCsp : 0 ≤ C_sp)
    (hsp : ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q.PosSemidef →
      Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000 →
      (normImmanant p (1 + Q)).re ≤ Real.exp (C_sp * Q.trace.re))
    {k : ℕ} {Ptot Qtot : Matrix (Fin n) (Fin n) ℂ} (q : Fin n → Fin k → ℂ)
    (hPtot : Ptot.PosSemidef) (hdom : (Ptot + Qtot - A).PosSemidef)
    (hgram : ∀ i j, Qtot i j = ∑ r, q i r * star (q j r))
    (hk : 1000 * (k * (YoungDiagram.ofPartition p).rowLen 0) ≤ n)
    {F2 : ℝ} (hF2 : ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤ F2)
    (hF2B : √F2 ≤ (201 / 1000 : ℝ) * ((999 / 1000 : ℝ) * n) ^ ((1 : ℝ) / 3)) :
    (normImmanant p A).re ≤ Real.exp (∑ i, (√((Qtot i i).re) + max ((Ptot i i).re - 1) 0) +
      75 / √((999 / 1000 : ℝ) * n) * F2 +
      C_sp * (∑ i, (Qtot i i).re + ∑ i, √((Qtot i i).re))) := by
  classical
  set r := (YoungDiagram.ofPartition p).rowLen 0 with hr
  set θ : Fin n → ℝ := fun i => (√((Qtot i i).re))⁻¹ with hθ
  obtain ⟨hqd0, hθpos, hwY, W, hWeq, hQtil, htrQ⟩ := spike_facts q hgram θ (fun i => rfl)
  have hF20 : 0 ≤ F2 := le_trans (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity) hF2
  have hnR : (10 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (999 / 1000 : ℝ) * n := by positivity
  set c := 75 / √((999 / 1000 : ℝ) * n) with hc
  set Mb := Real.exp (∑ i, (√((Qtot i i).re) + max ((Ptot i i).re - 1) 0) + c * F2) with hMb
  have hkn : k * r ≤ n / 1000 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith [hk])
  have hbulkM : ∀ S : Finset (Fin n), S.card ≤ k * r →
      ∀ β : Nat.Partition (n - S.card),
        (YoungDiagram.ofPartition β).rowLen 0 ≤ r →
        (YoungDiagram.ofPartition β).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 →
        (normImmanant β ((decoupleY Ptot Qtot θ).submatrix (complEmb S) (complEmb S))).re ≤
          Mb := by
    intro S hS β hβr hβc
    have hS1000 : 1000 * S.card ≤ n := by
      have := Nat.mul_le_mul_left 1000 hS
      omega
    have hSn : S.card ≤ n := by omega
    have hNr : ((n - S.card : ℕ) : ℝ) = n - S.card := by rw [Nat.cast_sub hSn]
    have hS' : 1000 * (S.card : ℝ) ≤ n := by exact_mod_cast hS1000
    have hN1 : (999 / 1000 : ℝ) * n ≤ ((n - S.card : ℕ) : ℝ) := by rw [hNr]; linarith
    have hN2 : n - S.card ≤ n := Nat.sub_le _ _
    have hβrow : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n :=
      (Nat.cast_le.2 hβr).trans hrow
    have hβcol : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ Real.sqrt n :=
      (Nat.cast_le.2 hβc).trans hcol
    have hFB : √F2 ≤ (201 / 1000 : ℝ) * (((n - S.card : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) :=
      hF2B.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn0.le hN1 (by norm_num)) (by norm_num))
    have hNpos : 0 < √(((n - S.card : ℕ) : ℝ)) := Real.sqrt_pos.2 (hn0.trans_le hN1)
    have h := bulk_block_le β hPtot θ hwY (complEmb S) (complEmb S).injective
      (c := 75 / √(((n - S.card : ℕ) : ℝ))) (by positivity) hF20 hF2 hFB
      (fun E hE hFE => derangement_bound_0431 hn hN1 hN2 β hβrow hβcol E hE hFE)
    refine h.trans (Real.exp_le_exp.2 ?_)
    have hcc : 75 / √(((n - S.card : ℕ) : ℝ)) ≤ c :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hn0) (Real.sqrt_le_sqrt hN1)
    have := mul_le_mul_of_nonneg_right hcc hF20
    linarith
  have hchain : (normImmanant p A).re ≤
      Mb * Real.exp (C_sp * (∑ i, (Qtot i i).re + ∑ i, √((Qtot i i).re))) := by
    refine (normImmanant_mono_of_le p hA hdom).trans ?_
    refine (normImmanant_add_le_decouple_of_shape p hPtot q hgram θ hθpos Mb hbulkM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hrank : (decoupleQ Qtot θ).rank * r ≤ n / 1000 := by
      have h1 : (decoupleQ Qtot θ).rank ≤ k := by
        rw [hWeq]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
      exact (Nat.mul_le_mul_right _ h1).trans hkn
    refine (hsp _ hQtil hrank).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left htrQ hCsp
  rw [hMb, ← Real.exp_add] at hchain
  exact hchain

end Decouple

/-! ### Spectral sums bounded by the permanent -/

section SpectralSums

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

/-- **Giant trace via the continuous Good-Set bound** (at `θ = 30`,
`t₀ = 1/50`, `ε = 47/100`): for `B ≥ 3100` and `0 ≤ λ ≤ log B - 21`,
`λ ∑_{α_j > B} α_j ≤ (62000/13959) log per A`. -/
theorem giant_trace_mul_le_0423 (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {B lam : ℝ}
    (hB : 3100 ≤ B) (hlam0 : 0 ≤ lam) (hlam : lam ≤ Real.log B - 21) :
    (∑ j, cut B (hA.isHermitian.eigenvalues j)) * lam ≤
      62000 / 13959 * Real.log A.permanent.re := by
  have h := log_permanent_ge_continuousGoodSet_0423 hA hdiag
  set ev := hA.isHermitian.eigenvalues
  have hpt : ∀ j, cut B (ev j) * lam ≤ 100 / 99 * (if 31 < ev j then
      (ev j - 31) * max 0 (Real.log (ev j - 31) - 20) else 0) := by
    intro j
    set x := ev j
    by_cases hx : B < x
    · have h31 : 31 < x := by linarith
      simp only [cut, hx, h31, ↓reduceIte]
      have hx31 : 0 < x - 31 := by linarith
      have h99 : x ≤ 100 / 99 * (x - 31) := by linarith
      have hlog : Real.log B - 1 ≤ Real.log (x - 31) := by
        have hB0 : 0 < B := by linarith
        have h1 : Real.log B - 1 = Real.log (B / Real.exp 1) := by
          rw [Real.log_div hB0.ne' (Real.exp_pos 1).ne', Real.log_exp]
        rw [h1]
        refine Real.log_le_log (div_pos hB0 (Real.exp_pos 1)) ?_
        have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [div_le_iff₀ (Real.exp_pos 1)]
        nlinarith
      have hm : lam ≤ max 0 (Real.log (x - 31) - 20) :=
        le_trans (by linarith) (le_max_right _ _)
      calc x * lam ≤ (100 / 99 * (x - 31)) * lam := mul_le_mul_of_nonneg_right h99 hlam0
        _ ≤ (100 / 99 * (x - 31)) * max 0 (Real.log (x - 31) - 20) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    · simp only [cut, hx, ↓reduceIte, zero_mul]
      have : 0 ≤ (if 31 < x then (x - 31) * max 0 (Real.log (x - 31) - 20) else 0) := by
        split_ifs with h31
        · exact mul_nonneg (by linarith) (le_max_left _ _)
        · exact le_rfl
      positivity
  calc (∑ j, cut B (ev j)) * lam = ∑ j, cut B (ev j) * lam := Finset.sum_mul _ _ _
    _ ≤ ∑ j, 100 / 99 * (if 31 < ev j then
          (ev j - 31) * max 0 (Real.log (ev j - 31) - 20) else 0) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = 100 / 99 * ∑ j, (if 31 < ev j then
          (ev j - 31) * max 0 (Real.log (ev j - 31) - 20) else 0) := by rw [Finset.mul_sum]
    _ ≤ 100 / 99 * (620 / 141 * Real.log A.permanent.re) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith
    _ = 62000 / 13959 * Real.log A.permanent.re := by ring

/-- **Bulk Frobenius sum**: for
`B ≥ 8`, `∑_j (α_j 1[α_j ≤ B] - 1)² ≤ (25000/19 + 3111 B) log per A + (∑_{α_j > B} α_j) / B`. -/
theorem bulk_sum_le (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {B : ℝ} (hB : 8 ≤ B) :
    ∑ j, (hA.isHermitian.eigenvalues j - cut B (hA.isHermitian.eigenvalues j) - 1) ^ 2 ≤
      (25000 / 19 + 3111 * B) * Real.log A.permanent.re +
        (∑ j, cut B (hA.isHermitian.eigenvalues j)) / B := by
  set ev := hA.isHermitian.eigenvalues with hev
  set P := Real.log A.permanent.re
  have hev0 : ∀ j, 0 ≤ ev j := fun j => hA.eigenvalues_nonneg j
  have hmid := log_permanent_ge_mid_range_0431 hA hdiag (M := 8) (by norm_num)
  have htail := log_permanent_ge_upper_tail hA hdiag (L_thr := 2) (by norm_num)
  set T4 := ∑ j, (if 2 * 2 < ev j then ev j - 2 * 2 else 0) with hT4
  have hT40 : 0 ≤ T4 := Finset.sum_nonneg fun j _ => by split_ifs <;> linarith
  have hlog : (8 / 1037 : ℝ) ≤ Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 1029 / 1037) (by norm_num)
    have e : Real.log (1029 / 1037 : ℝ) = - Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by
      rw [← Real.log_inv]
      norm_num
    rw [e] at h
    linarith
  have hT4le : T4 ≤ 3111 / 2 * P := by
    have h1 : (1 / 12 : ℝ) * (8 / 1037) * T4 ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) hT40) htail
    linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) htail
  have hpw : ∀ j, (ev j - cut B (ev j) - 1) ^ 2 ≤
      (if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) +
        2 * B * (if 2 * 2 < ev j then ev j - 2 * 2 else 0) + cut B (ev j) / B :=
    fun j => bulk_pointwise hB (hev0 j)
  calc ∑ j, (ev j - cut B (ev j) - 1) ^ 2
      ≤ ∑ j, ((if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) +
        2 * B * (if 2 * 2 < ev j then ev j - 2 * 2 else 0) + cut B (ev j) / B) :=
        Finset.sum_le_sum fun j _ => hpw j
    _ = ∑ j, (if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) + 2 * B * T4 +
          (∑ j, cut B (ev j)) / B := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ (1 + (8 - 1) ^ 2) / (19 / 500 : ℝ) * P + 2 * B * (3111 / 2 * P) +
          (∑ j, cut B (ev j)) / B := by
        gcongr
    _ = _ := by ring

end SpectralSums

/-! ### Numerical constants and the scale `τ = n^{1/240}` -/

section Constants

theorem exp_one_pow_lt {m : ℕ} (hm : m ≠ 0) :
    Real.exp m < (2.7182818286 : ℝ) ^ m := by
  rw [show (m : ℝ) = m * 1 by ring, Real.exp_natCast_mul]
  exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hm

theorem log_ten_gt : (23 / 10 : ℝ) < Real.log 10 := by
  have h1 : Real.exp ((23 : ℕ) : ℝ) < 10 ^ 10 :=
    (exp_one_pow_lt (by norm_num)).trans (by norm_num)
  have h2 : ((23 : ℕ) : ℝ) < Real.log (10 ^ 10) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact h1
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

/-- If `exp (m x) < c^m` with `c > 0` then `exp x < c`. -/
theorem exp_lt_of_pow {x c : ℝ} {m : ℕ} (hc : 0 ≤ c)
    (h : Real.exp (m * x) < c ^ m) : Real.exp x < c := by
  rw [Real.exp_natCast_mul] at h
  exact lt_of_pow_lt_pow_left₀ m hc h

theorem exp_euler_le_two : Real.exp Real.eulerMascheroniConstant ≤ 2 := by
  have h1 : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (2 / 3) :=
    Real.exp_le_exp.2 Real.eulerMascheroniConstant_lt_two_thirds.le
  have h2 : Real.exp (2 / 3) < 2 := by
    refine exp_lt_of_pow (m := 3) (by norm_num) ?_
    have := exp_one_pow_lt (m := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  linarith

theorem exp_one_add_euler_le_six :
    Real.exp (1 + Real.eulerMascheroniConstant) ≤ 6 := by
  have h1 : Real.exp (1 + Real.eulerMascheroniConstant) ≤ Real.exp (5 / 3) :=
    Real.exp_le_exp.2 (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])
  have h2 : Real.exp (5 / 3) < 6 := by
    refine exp_lt_of_pow (m := 3) (by norm_num) ?_
    have := exp_one_pow_lt (m := 5) (by norm_num)
    norm_num at this ⊢
    linarith
  linarith

theorem exp_three_le : Real.exp 3 ≤ 201 / 10 := by
  have := exp_one_pow_lt (m := 3) (by norm_num)
  norm_num at this
  linarith

/-- The scale `τ = n^{1/240}` for `n ≥ 10^240`, with `ℓ = log τ`. -/
theorem tau_facts {n : ℕ} (hn : 10 ^ 240 ≤ n) {ℓ τ : ℝ} (hℓ : ℓ = Real.log n / 240)
    (hτ : τ = Real.exp ℓ) :
    10 ≤ τ ∧ 23 / 10 ≤ ℓ ∧ ℓ ≤ τ ∧ τ ^ 240 = n ∧ √(n : ℝ) = τ ^ 120 ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) = τ ^ 80 ∧ Real.log n = 240 * ℓ ∧ Real.log τ = ℓ := by
  have hn' : ((10 : ℝ) ^ 240) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn'
  have hlogn : Real.log n = 240 * ℓ := by rw [hℓ]; ring
  have hℓ10 : Real.log 10 ≤ ℓ := by
    have h := Real.log_le_log (by positivity) hn'
    rw [Real.log_pow] at h
    push_cast at h
    rw [hℓ]
    linarith
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact (Real.exp_pos _).le
  have h240 : τ ^ 240 = n := by
    rw [hτ, ← Real.exp_natCast_mul]
    push_cast
    rw [← hlogn, Real.exp_log hnpos]
  refine ⟨?_, by linarith [log_ten_gt], ?_, h240, ?_, ?_, hlogn, by rw [hτ, Real.log_exp]⟩
  · rw [hτ]
    calc (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ℓ := Real.exp_le_exp.2 hℓ10
  · rw [hτ]
    linarith [Real.add_one_le_exp ℓ]
  · rw [← h240, show τ ^ 240 = (τ ^ 120) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hτ0 _)]
  · rw [← h240, show τ ^ 240 = (τ ^ 80) ^ 3 by ring,
      show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (pow_nonneg hτ0 _) (by norm_num)]

/-- Comparison of monomials in `τ ≥ 10`. -/
theorem scale_pow {τ c d : ℝ} (hτ : 10 ≤ τ) {a b : ℕ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hcd : c ≤ d * 10 ^ (b - a)) : c * τ ^ a ≤ d * τ ^ b := by
  have hτ0 : 0 ≤ τ := by linarith
  have h1 : (10 : ℝ) ^ (b - a) ≤ τ ^ (b - a) := pow_le_pow_left₀ (by norm_num) hτ _
  have h2 : τ ^ b = τ ^ a * τ ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
  rw [h2]
  calc c * τ ^ a ≤ d * 10 ^ (b - a) * τ ^ a :=
        mul_le_mul_of_nonneg_right hcd (pow_nonneg hτ0 _)
    _ ≤ d * τ ^ (b - a) * τ ^ a := by gcongr
    _ = d * (τ ^ a * τ ^ (b - a)) := by ring

/-- From `x τ^a ≤ c τ^b` with `a ≤ b`, deduce `x ≤ c τ^(b-a)`. -/
theorem le_of_mul_pow_le {τ x c : ℝ} (hτ : 0 < τ) {a b : ℕ} (hab : a ≤ b)
    (h : x * τ ^ a ≤ c * τ ^ b) : x ≤ c * τ ^ (b - a) := by
  have h2 : c * τ ^ b = (c * τ ^ (b - a)) * τ ^ a := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  rw [h2] at h
  exact le_of_mul_le_mul_right h (pow_pos hτ _)

end Constants

/-! ### The arithmetic of the certification at `n ≥ 10^240` -/

section Arith0423

variable {τ ℓ P T k₁ k₂ : ℝ}

theorem k_bounds_0423 (hτ : 10 ≤ τ) (hP : P ≤ 168 * τ ^ 121) (hT : T ≤ 1024 / 10000 * P)
    (hk₁ : k₁ * τ ^ 28 ≤ T) (hk₂ : k₂ * τ ^ 54 ≤ T) :
    T ≤ 172032 / 10000 * τ ^ 121 ∧ k₁ ≤ 172032 / 10000 * τ ^ 93 ∧
      k₂ ≤ 172032 / 10000 * τ ^ 67 := by
  have hτ0 : 0 < τ := by linarith
  have hT' : T ≤ 172032 / 10000 * τ ^ 121 := by linarith
  refine ⟨hT', ?_, ?_⟩
  · exact le_of_mul_pow_le (a := 28) (b := 121) hτ0 (by norm_num) (hk₁.trans hT')
  · exact le_of_mul_pow_le (a := 54) (b := 121) hτ0 (by norm_num) (hk₂.trans hT')

theorem rank_arith_0423 {r : ℝ} (hτ : 10 ≤ τ) (hP : P ≤ 168 * τ ^ 121)
    (hT : T ≤ 1024 / 10000 * P) (hk₁ : k₁ * τ ^ 28 ≤ T)
    (hk₂ : k₂ * τ ^ 54 ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 1019 / 250 * τ ^ 120) :
    1000 * ((k₁ + k₂) * r) ≤ τ ^ 240 := by
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨-, hk₁', hk₂'⟩ := k_bounds_0423 hτ hP hT hk₁ hk₂
  have h67 : τ ^ 67 ≤ τ ^ 93 := pow_le_pow_right₀ hτ1 (by norm_num)
  have hsum : (k₁ + k₂) * r ≤ (2 * (172032 / 10000) * τ ^ 93) * (1019 / 250 * τ ^ 120) :=
    mul_le_mul (by nlinarith) hr hr0 (by positivity)
  have e : (2 * (172032 / 10000) * τ ^ 93) * (1019 / 250 * τ ^ 120) =
      (2 * (172032 / 10000) * (1019 / 250)) * τ ^ 213 := by ring
  have hfin := scale_pow hτ (a := 213) (b := 240) (by norm_num) (d := 1) (by norm_num)
    (c := 1000 * (2 * (172032 / 10000) * (1019 / 250))) (by norm_num)
  nlinarith

theorem frob_arith_0423 {TL₁ TL₂ FA F2 : ℝ} (hτ : 10 ≤ τ) (hℓ0 : 0 ≤ ℓ) (hℓτ : ℓ ≤ τ)
    (hP : P ≤ 168 * τ ^ 121) (hT : T ≤ 1024 / 10000 * P) (hk₁ : k₁ * τ ^ 28 ≤ T)
    (hk₂ : k₂ * τ ^ 54 ≤ T) (hTL₂0 : 0 ≤ TL₂) (hTL₁ : TL₁ ≤ 2 * k₁ * (240 * ℓ + 4))
    (hTL₂ : TL₂ ≤ 2 * k₂ * (240 * ℓ + 4))
    (hFA : FA ≤ (25000 / 19 + 3111 * τ ^ 28) * P + T / τ ^ 28)
    (hF2 : F2 ≤ 3 * FA + 3 * (1 + 1 / (33 / 256)) ^ 2 * (τ ^ 54 * TL₁ + TL₂ ^ 2)) :
    F2 ≤ (2 / 10 * τ ^ 80) ^ 2 := by
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨hT', hk₁', hk₂'⟩ := k_bounds_0423 hτ hP hT hk₁ hk₂
  have hℓ' : 240 * ℓ + 4 ≤ 244 * τ := by linarith
  have hℓ0' : 0 ≤ 240 * ℓ + 4 := by linarith
  set c := (172032 / 10000 : ℝ) with hc
  have hTL₁' : TL₁ ≤ 488 * c * τ ^ 94 := by
    calc TL₁ ≤ 2 * k₁ * (240 * ℓ + 4) := hTL₁
      _ ≤ 2 * (c * τ ^ 93) * (244 * τ) := by gcongr
      _ = 488 * c * τ ^ 94 := by ring
  have hTL₂' : TL₂ ≤ 488 * c * τ ^ 68 := by
    calc TL₂ ≤ 2 * k₂ * (240 * ℓ + 4) := hTL₂
      _ ≤ 2 * (c * τ ^ 67) * (244 * τ) := by gcongr
      _ = 488 * c * τ ^ 68 := by ring
  have hFA' : FA ≤ (25000 / 19 * 168 + 3111 * 168 + c) * τ ^ 149 := by
    have h1 : (25000 / 19 + 3111 * τ ^ 28) * P ≤ (25000 / 19 + 3111 * τ ^ 28) * (168 * τ ^ 121) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have h2 : T / τ ^ 28 ≤ c * τ ^ 93 := by
      rw [div_le_iff₀ (by positivity)]
      calc T ≤ c * τ ^ 121 := hT'
        _ = c * τ ^ 93 * τ ^ 28 := by ring
    have h3 : τ ^ 121 ≤ τ ^ 149 := pow_le_pow_right₀ hτ1 (by norm_num)
    have h4 : τ ^ 93 ≤ τ ^ 149 := pow_le_pow_right₀ hτ1 (by norm_num)
    have e : (25000 / 19 + 3111 * τ ^ 28) * (168 * τ ^ 121) =
        25000 / 19 * 168 * τ ^ 121 + 3111 * 168 * τ ^ 149 := by ring
    nlinarith
  have hY : τ ^ 54 * TL₁ ≤ 488 * c * τ ^ 148 := by
    calc τ ^ 54 * TL₁ ≤ τ ^ 54 * (488 * c * τ ^ 94) := by gcongr
      _ = 488 * c * τ ^ 148 := by ring
  have hZ : TL₂ ^ 2 ≤ (488 * c) ^ 2 * τ ^ 136 := by
    calc TL₂ ^ 2 ≤ (488 * c * τ ^ 68) ^ 2 := pow_le_pow_left₀ hTL₂0 hTL₂' 2
      _ = (488 * c) ^ 2 * τ ^ 136 := by ring
  have hb : 3 * (1 + 1 / (33 / 256 : ℝ)) ^ 2 = 3 * (289 / 33) ^ 2 := by norm_num
  rw [hb] at hF2
  have s1 := scale_pow hτ (a := 149) (b := 160) (by norm_num) (d := 1 / 75) (by norm_num)
    (c := 3 * (25000 / 19 * 168 + 3111 * 168 + c)) (by rw [hc]; norm_num)
  have s2 := scale_pow hτ (a := 148) (b := 160) (by norm_num) (d := 1 / 75) (by norm_num)
    (c := 3 * (289 / 33) ^ 2 * (488 * c)) (by rw [hc]; norm_num)
  have s3 := scale_pow hτ (a := 136) (b := 160) (by norm_num) (d := 1 / 75) (by norm_num)
    (c := 3 * (289 / 33) ^ 2 * (488 * c) ^ 2) (by rw [hc]; norm_num)
  have e : (2 / 10 * τ ^ 80) ^ 2 = 4 / 100 * τ ^ 160 := by ring
  rw [e]
  have hpos : (0 : ℝ) ≤ 3 * (289 / 33) ^ 2 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hY hZ) hpos]

theorem prefix_main_le_0423 (hℓ : 23 / 10 ≤ ℓ) (hP0 : 0 < P) (hT0 : 0 ≤ T)
    (hT : T ≤ 1024 / 10000 * P) : √(P / (24 * ℓ) * T) ≤ 4308 / 100000 * P := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : P / (24 * ℓ) ≤ P / (552 / 10) :=
    div_le_div_of_nonneg_left hP0.le (by norm_num) (by linarith)
  calc P / (24 * ℓ) * T ≤ P / (552 / 10) * (1024 / 10000 * P) :=
        mul_le_mul h1 hT hT0 (by positivity)
    _ = 1024 / 552000 * P ^ 2 := by ring
    _ ≤ (4308 / 100000) ^ 2 * P ^ 2 := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg P)
    _ = (4308 / 100000 * P) ^ 2 := by ring

theorem prefix_tail_a_0423 {C kg : ℝ} (hτ : 10 ≤ τ) (hℓ0 : 0 ≤ ℓ) (hℓτ : ℓ ≤ τ) (hP0 : 0 < P)
    (hC0 : 0 ≤ C) (hC6 : C ≤ 6) (hkg0 : 0 ≤ kg) (hkgP : kg * τ ^ 28 ≤ 1024 / 10000 * P) :
    √(C * kg) * (√(24 * ℓ / P) * τ ^ 12) ≤ τ ^ 12 := by
  have hτ0 : 0 < τ := by linarith
  have hCk0 : 0 ≤ C * kg := mul_nonneg hC0 hkg0
  rw [← mul_assoc, ← Real.sqrt_mul hCk0]
  have h27 : (10 : ℝ) ^ 27 ≤ τ ^ 27 := pow_le_pow_left₀ (by norm_num) hτ 27
  have h4 : kg * (144 * τ) ≤ P := by
    have h2 : kg * (144 * τ) * τ ^ 27 ≤ P * τ ^ 27 := by
      have e : kg * (144 * τ) * τ ^ 27 = 144 * (kg * τ ^ 28) := by ring
      have h3 : P * 10 ^ 27 ≤ P * τ ^ 27 := mul_le_mul_of_nonneg_left h27 hP0.le
      rw [e]
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h5 : C * kg * (24 * ℓ) ≤ 6 * kg * (24 * τ) := by
    have h6 : C * kg ≤ 6 * kg := mul_le_mul_of_nonneg_right hC6 hkg0
    exact mul_le_mul h6 (by linarith) (by linarith [hℓτ, hτ]) (by positivity)
  have h1 : C * kg * (24 * ℓ / P) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hP0]
    linarith
  have h7 : √(C * kg * (24 * ℓ / P)) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  calc √(C * kg * (24 * ℓ / P)) * τ ^ 12 ≤ 1 * τ ^ 12 :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = τ ^ 12 := one_mul _

theorem prefix_XY_0423 {C kg : ℝ} (hτ : 10 ≤ τ) (hP0 : 0 < P) (hC0 : 0 ≤ C) (hC6 : C ≤ 6)
    (hkg0 : 0 ≤ kg) (hkgP : kg * τ ^ 28 ≤ 1024 / 10000 * P) :
    √(C * kg) * √(P / 2) ≤ P / τ ^ 14 := by
  have hτ0 : 0 < τ := by linarith
  have hCk0 : 0 ≤ C * kg := mul_nonneg hC0 hkg0
  rw [← Real.sqrt_mul hCk0, Real.sqrt_le_left (by positivity), div_pow, ← pow_mul,
    le_div_iff₀ (by positivity)]
  have e : C * kg * (P / 2) * τ ^ (14 * 2) = C * (kg * τ ^ 28) * (P / 2) := by ring
  rw [e]
  have h1 : C * (kg * τ ^ 28) ≤ 6 * (1024 / 10000 * P) :=
    mul_le_mul hC6 hkgP (by positivity) (by norm_num)
  have h2 : C * (kg * τ ^ 28) * (P / 2) ≤ 6 * (1024 / 10000 * P) * (P / 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : 6 * (1024 / 10000 * P) * (P / 2) ≤ P ^ 2 := by
    have : 6 * (1024 / 10000 * P) * (P / 2) = 3072 / 10000 * P ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_left (sq_nonneg P) (by norm_num)
  linarith

theorem prefix_tail_c_0423 {C kg Mt : ℝ} (hτ : 10 ≤ τ) (hP1 : 1 ≤ P) (hC0 : 0 ≤ C)
    (hC6 : C ≤ 6) (hkg0 : 0 ≤ kg) (hkgP : kg * τ ^ 28 ≤ 1024 / 10000 * P) (hMt0 : 0 ≤ Mt)
    (hMt : Mt ≤ 2 * (P + 1)) :
    √(C * kg) * √(P / 2) * (2 * Real.exp 3 * √(2 * Mt / P)) ≤
      2 * (201 / 10) * (P / τ ^ 13) := by
  have hτ0 : 0 < τ := by linarith
  have hP0 : 0 < P := by linarith
  have hCk0 : 0 ≤ C * kg := mul_nonneg hC0 hkg0
  have e1 : √(P / 2) * √(2 * Mt / P) = √Mt := by
    rw [← Real.sqrt_mul (by positivity), show P / 2 * (2 * Mt / P) = Mt by field_simp]
  have e2 : √(C * kg) * √Mt = √(C * kg * Mt) := (Real.sqrt_mul hCk0 Mt).symm
  have e : √(C * kg) * √(P / 2) * (2 * Real.exp 3 * √(2 * Mt / P)) =
      2 * Real.exp 3 * √(C * kg * Mt) := by
    calc √(C * kg) * √(P / 2) * (2 * Real.exp 3 * √(2 * Mt / P))
        = 2 * Real.exp 3 * (√(C * kg) * (√(P / 2) * √(2 * Mt / P))) := by ring
      _ = 2 * Real.exp 3 * √(C * kg * Mt) := by rw [e1, e2]
  rw [e]
  have h1 : √(C * kg * Mt) ≤ P / τ ^ 13 := by
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    obtain ⟨X, hX⟩ : ∃ X, X = C * kg * Mt * (τ ^ 13) ^ 2 := ⟨_, rfl⟩
    rw [← hX]
    have h3 : Mt ≤ 4 * P := by linarith
    have h4 : C * Mt ≤ 6 * (4 * P) := mul_le_mul hC6 h3 hMt0 (by norm_num)
    have h2 : X * τ ^ 2 ≤ 6 * (4 * P) * (1024 / 10000 * P) := by
      have e2 : X * τ ^ 2 = C * Mt * (kg * τ ^ 28) := by rw [hX]; ring
      rw [e2]
      exact mul_le_mul h4 hkgP (by positivity) (by positivity)
    have h5 : (100 : ℝ) ≤ τ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hτ 2
      norm_num at this
      linarith
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have h6 : X * 100 ≤ X * τ ^ 2 := mul_le_mul_of_nonneg_left h5 hX0
    have h7 : 6 * (4 * P) * (1024 / 10000 * P) = 24576 / 10000 * P ^ 2 := by ring
    have h8 : X * 100 ≤ 24576 / 10000 * P ^ 2 := h6.trans (h2.trans h7.le)
    nlinarith [sq_nonneg P]
  have he3 := exp_three_le
  have hpos : 0 ≤ √(C * kg * Mt) := Real.sqrt_nonneg _
  calc 2 * Real.exp 3 * √(C * kg * Mt) ≤ 2 * (201 / 10) * (P / τ ^ 13) :=
      mul_le_mul (by linarith) h1 hpos (by norm_num)

/-- The right side of the unified prefix bound at `u_cut = 24 ℓ` is at most
`0.04408 P`: the Cauchy–Schwarz term is at most `0.04308 P` and the three tail terms together
at most `0.001 P`. -/
theorem prefix_rhs_le_0423 {kg Mt : ℝ} (hτ : 10 ≤ τ) (hℓ : 23 / 10 ≤ ℓ) (hℓτ : ℓ ≤ τ)
    (hexp : Real.exp ℓ = τ) (hPτ : τ ^ 20 ≤ P) (hT : T ≤ 1024 / 10000 * P)
    (hkg0 : 0 ≤ kg) (hkg : kg * τ ^ 28 ≤ T) (hMt0 : 0 ≤ Mt) (hMt : Mt ≤ 2 * (P + 1)) :
    √(P / (24 * ℓ) * T) + √(Real.exp (1 + Real.eulerMascheroniConstant) * kg) *
      (√(24 * ℓ / P) * Real.exp (24 * ℓ / 2) + √(P / 2) *
        (2 * Real.exp (24 * ℓ / 2) / (24 * ℓ / 2) ^ ((3 : ℝ) / 2) +
          2 * Real.exp 3 * √(2 * Mt / P))) ≤ 4408 / 100000 * P := by
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPτ
  have hP1 : 1 ≤ P := le_trans (one_le_pow₀ hτ1) hPτ
  set C := Real.exp (1 + Real.eulerMascheroniConstant) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  have hC6 : C ≤ 6 := exp_one_add_euler_le_six
  have he12 : Real.exp (24 * ℓ / 2) = τ ^ 12 := by
    rw [show 24 * ℓ / 2 = ((12 : ℕ) : ℝ) * ℓ by push_cast; ring, Real.exp_natCast_mul, hexp]
  rw [he12]
  have hT0 : 0 ≤ T := le_trans (by positivity) hkg
  have hkgP : kg * τ ^ 28 ≤ 1024 / 10000 * P := hkg.trans hT
  have hm := prefix_main_le_0423 hℓ hP0 hT0 hT
  have ha := prefix_tail_a_0423 hτ (by linarith) hℓτ hP0 hC0 hC6 hkg0 hkgP
  have hXY := prefix_XY_0423 hτ hP0 hC0 hC6 hkg0 hkgP
  have hc := prefix_tail_c_0423 hτ hP1 hC0 hC6 hkg0 hkgP hMt0 hMt
  have hr32 : 24 * ℓ / 2 ≤ (24 * ℓ / 2) ^ ((3 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 24 * ℓ / 2) (y := 1) (z := 3 / 2)
      (by linarith) (by norm_num)
    rwa [Real.rpow_one] at h
  have hb : 2 * τ ^ 12 / (24 * ℓ / 2) ^ ((3 : ℝ) / 2) ≤ 2 * τ ^ 12 / (276 / 10) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hb0 : 0 ≤ 2 * τ ^ 12 / (24 * ℓ / 2) ^ ((3 : ℝ) / 2) :=
    div_nonneg (by positivity) (le_trans (by linarith) hr32)
  have hbb : √(C * kg) * √(P / 2) * (2 * τ ^ 12 / (24 * ℓ / 2) ^ ((3 : ℝ) / 2)) ≤
      P / τ ^ 14 * (2 * τ ^ 12 / (276 / 10)) := mul_le_mul hXY hb hb0 (by positivity)
  have hτ2 : P / τ ^ 14 * (2 * τ ^ 12 / (276 / 10)) ≤ P / 1380 := by
    have e : P / τ ^ 14 * (2 * τ ^ 12 / (276 / 10)) = P / (138 / 10 * τ ^ 2) := by
      field_simp
      ring
    rw [e]
    have h2 : (100 : ℝ) ≤ τ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hτ 2
      norm_num at this
      linarith
    exact div_le_div_of_nonneg_left hP0.le (by norm_num) (by linarith)
  have hτ8 : τ ^ 12 * 10 ^ 8 ≤ P := by
    have h8 : (10 : ℝ) ^ 8 ≤ τ ^ 8 := pow_le_pow_left₀ (by norm_num) hτ 8
    have e : τ ^ 12 * τ ^ 8 = τ ^ 20 := by ring
    have : τ ^ 12 * 10 ^ 8 ≤ τ ^ 12 * τ ^ 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith
  have hτ13 : 2 * (201 / 10) * (P / τ ^ 13) ≤ P / 10 ^ 10 := by
    have h13 : (10 : ℝ) ^ 13 ≤ τ ^ 13 := pow_le_pow_left₀ (by norm_num) hτ 13
    have h1 : P / τ ^ 13 ≤ P / 10 ^ 13 := div_le_div_of_nonneg_left hP0.le (by positivity) h13
    have e : 2 * (201 / 10) * (P / 10 ^ 13) = 402 / 10000 * (P / 10 ^ 10) := by ring
    have h2 : 0 ≤ P / 10 ^ 10 := by positivity
    have h3 : 2 * (201 / 10) * (P / τ ^ 13) ≤ 2 * (201 / 10) * (P / 10 ^ 13) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith
  have e : √(P / (24 * ℓ) * T) + √(C * kg) *
      (√(24 * ℓ / P) * τ ^ 12 + √(P / 2) *
        (2 * τ ^ 12 / (24 * ℓ / 2) ^ ((3 : ℝ) / 2) + 2 * Real.exp 3 * √(2 * Mt / P))) =
      √(P / (24 * ℓ) * T) + √(C * kg) * (√(24 * ℓ / P) * τ ^ 12) +
        √(C * kg) * √(P / 2) * (2 * τ ^ 12 / (24 * ℓ / 2) ^ ((3 : ℝ) / 2)) +
        √(C * kg) * √(P / 2) * (2 * Real.exp 3 * √(2 * Mt / P)) := by ring
  rw [e]
  linarith

/-- **The final contradiction at `n ≥ 10^240`**: with the trace `T ≤ 0.1024 P`, the square-root
sum at most `(17/16) · 0.04408 P`, the diagonal excess and the derangement term at most
`P / 1000` each, the decoupled bound gives `log I_λ(A) < 0.85 P < P`. -/
theorem final_arith_0423 {TL₁ TL₂ D F2 c Qtr Qsq : ℝ} (hτ : 10 ≤ τ) (hℓτ : ℓ ≤ τ)
    (hP0 : 0 < P) (hPlo : 47 / 4000 * (201 / 1000 * τ ^ 80) ≤ P) (hT : T ≤ 1024 / 10000 * P)
    (hk₁0 : 0 ≤ k₁) (hk₂0 : 0 ≤ k₂) (hk₁ : k₁ * τ ^ 28 ≤ T) (hk₂ : k₂ * τ ^ 54 ≤ T)
    (hTL₁ : TL₁ ≤ 2 * k₁ * (240 * ℓ + 4)) (hTL₂ : TL₂ ≤ 2 * k₂ * (240 * ℓ + 4))
    (hD : D ≤ (1 + 1 / (33 / 256)) * (TL₁ + TL₂)) (hc : c ≤ 75 / (99 / 100 * τ ^ 120))
    (hF20 : 0 ≤ F2) (hF2 : F2 ≤ (2 / 10 * τ ^ 80) ^ 2) (hQtr : Qtr ≤ (17 / 16) ^ 2 * T)
    (hQsq : Qsq ≤ 17 / 16 * (4408 / 100000 * P))
    (hlt : P < Qsq + D + c * F2 + 491 / 100 * (Qtr + Qsq)) : False := by
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  -- the diagonal excess
  have hk₂' : k₂ * τ ^ 28 ≤ T := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hτ1 (by norm_num)) hk₂0) hk₂
  have hkk : (k₁ + k₂) * τ ^ 28 ≤ 2 * (1024 / 10000 * P) := by nlinarith
  have hℓ' : 240 * ℓ + 4 ≤ 244 * τ := by linarith
  have hTLsum : TL₁ + TL₂ ≤ 2 * (k₁ + k₂) * (244 * τ) := by
    have h1 : 2 * k₁ * (240 * ℓ + 4) ≤ 2 * k₁ * (244 * τ) :=
      mul_le_mul_of_nonneg_left hℓ' (by positivity)
    have h2 : 2 * k₂ * (240 * ℓ + 4) ≤ 2 * k₂ * (244 * τ) :=
      mul_le_mul_of_nonneg_left hℓ' (by positivity)
    nlinarith
  have hD' : D ≤ P / 1000 := by
    have h1 : (k₁ + k₂) * τ * τ ^ 27 ≤ 2 * (1024 / 10000 * P) := by
      calc (k₁ + k₂) * τ * τ ^ 27 = (k₁ + k₂) * τ ^ 28 := by ring
        _ ≤ _ := hkk
    have h27 : (10 : ℝ) ^ 27 ≤ τ ^ 27 := pow_le_pow_left₀ (by norm_num) hτ 27
    have h2 : (k₁ + k₂) * τ * 10 ^ 27 ≤ 2 * (1024 / 10000 * P) :=
      le_trans (mul_le_mul_of_nonneg_left h27 (by positivity)) h1
    have hb : (1 + 1 / (33 / 256 : ℝ)) = 289 / 33 := by norm_num
    rw [hb] at hD
    nlinarith
  -- the derangement term
  have hcF : c * F2 ≤ P / 1000 := by
    have h1 : c * F2 ≤ 75 / (99 / 100 * τ ^ 120) * (2 / 10 * τ ^ 80) ^ 2 :=
      mul_le_mul hc hF2 hF20 (by positivity)
    have h2 : 75 / (99 / 100 * τ ^ 120) * (2 / 10 * τ ^ 80) ^ 2 = 300 / 99 * τ ^ 40 := by
      field_simp
      ring
    have h3 := scale_pow hτ (a := 40) (b := 80) (by norm_num)
      (d := 47 / 4000 * (201 / 1000)) (by norm_num) (c := 1000 * (300 / 99)) (by norm_num)
    linarith
  linarith

end Arith0423

end CertifiedEngine

open CertifiedEngine QualAssembly

/-! ### No bounded-box violation at `n ≥ 10^240` -/

/-- **Explicit finite-order dominance for bounded-box partitions at `n ≥ 10^240`**. Let `n ≥
10^240`, let `A`
be an `n × n` PSD correlation matrix, and let `p ⊢ n` be a bounded-box partition (height `h` with
`h² ≤ n`, width at most `(1019/250) √n`). If a violation `per A < I_p(A)` would force the
permanent cap `log per A < 0.7 √n log n` (and the top-eigenvalue cap `α_j ≤ n^{0.51}`, which this
certificate does not need), then `I_p(A) ≤ per A`.

The certificate: the spectrum above `τ²⁸` (`τ = n^{1/240}`) is split into the bands `(τ²⁸, τ⁵⁴]`
and `(τ⁵⁴, ∞)`; each band is cut along a heavy set of size `⌈log per A⌉` and dominated by
`(1 + ε) Q_HH ⊕ (1 + ε⁻¹) Q_LL` with `ε = 33/256`. The giant trace is bounded by the continuous
Good-Set bound, the heavy square-root sum by the unified prefix bound,
the light parts by the layer-cake bound, the spike by the Naruse bound (`C_spike = 4.91`), and
the bulk by the derangement bound
(`c_eff = 0.201`, `c_der = 75`). The resulting bound is `log I_p(A) < 0.85 log per A`. -/
theorem no_boundedBox_violation_0423 (n : ℕ) (hn : 10 ^ 240 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hP_cap : A.permanent.re < (normImmanant p A).re →
      Real.log A.permanent.re < (7 / 10 : ℝ) * Real.sqrt n * Real.log n)
    (hα_cap : A.permanent.re < (normImmanant p A).re →
      ∀ j : Fin n, hA.isHermitian.eigenvalues j ≤ (n : ℝ) ^ (51 / 100 : ℝ)) :
    (normImmanant p A).re ≤ A.permanent.re := by
  classical
  -- the row condition and the eigenvalue cap are not needed by this certificate
  have _hrow := hrow
  have _hα_cap := hα_cap
  clear _hrow _hα_cap hrow hα_cap
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Real.log n / 240 := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = Real.exp ℓ := ⟨_, rfl⟩
  obtain ⟨hτ10, hℓ23, hℓτ, h240, hsqrt, hcube, hlogn, hlogτ⟩ := tau_facts hn hℓdef hτdef
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hexp : Real.exp ℓ = τ := hτdef.symm
  have hnR : (n : ℝ) = τ ^ 240 := h240.symm
  set P := Real.log A.permanent.re with hPdef
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hexpP : Real.exp P = A.permanent.re := Real.exp_log (by linarith)
  have key : ∀ X, (normImmanant p A).re ≤ Real.exp X → P < X := fun X hX => by
    rw [← Real.exp_lt_exp, hexpP]
    exact lt_of_lt_of_le hlt hX
  have hcap := hP_cap hlt
  rw [hsqrt, hlogn] at hcap
  have hPhi : P ≤ 168 * τ ^ 121 := by
    have h1 : (7 / 10 : ℝ) * τ ^ 120 * (240 * ℓ) ≤ 7 / 10 * τ ^ 120 * (240 * τ) := by gcongr
    have e : (7 / 10 : ℝ) * τ ^ 120 * (240 * τ) = 168 * τ ^ 121 := by ring
    linarith
  have hn20 : 10 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hn10 : 10 ^ 10 ≤ n := le_trans (by norm_num) hn
  have hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast hh
  -- Step 1: the Frobenius window gives `P ≥ (47/4000) (0.201) n^{1/3}`
  have hPlo : 47 / 4000 * (201 / 1000 * τ ^ 80) ≤ P := by
    have hF0 : 0 ≤ frobNorm (A - 1) := Real.sqrt_nonneg _
    refine step1_real (F := frobNorm (A - 1)) (P := P) (cd := 75) (s := τ ^ 120)
      (B := 201 / 1000 * τ ^ 80) hF0 (by positivity) ?_ ?_ ?_
      (log_permanent_ge_frobNorm hA hdiag) fun hFB => ?_
    · have : (10 : ℝ) ≤ τ ^ 80 := le_trans hτ10 (le_self_pow₀ hτ1 (by norm_num))
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have := scale_pow hτ10 (a := 0) (b := 120) (by norm_num) (d := 47 / 2000) (by norm_num)
        (c := 75) (by norm_num)
      simpa using this
    · have := scale_pow hτ10 (a := 80) (b := 120) (by norm_num) (d := 47 / 4000) (by norm_num)
        (c := 75 * (201 / 1000)) (by norm_num)
      linarith
    · have h := derangement_bound_0431 hn20 (N := n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        le_rfl p hW hcol (A - 1) (fun i => by simp [hdiag i]) (by rw [hcube]; exact hFB)
      rw [add_sub_cancel, hsqrt] at h
      exact key _ h
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  have hPτ20 : τ ^ 20 ≤ P := by
    have := scale_pow hτ10 (a := 20) (b := 80) (by norm_num) (d := 47 / 4000 * (201 / 1000))
      (by norm_num) (c := 1) (by norm_num)
    linarith
  -- the size of the heavy sets
  set M := ⌈P⌉₊ with hMdef
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hP0).ne'
  have hPM : P ≤ M := Nat.le_ceil P
  have hMP : (M : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
  have hMn : M < n := by
    have h1 := scale_pow hτ10 (a := 121) (b := 240) (by norm_num) (d := 1) (by norm_num)
      (c := 169) (by norm_num)
    have h2 : (1 : ℝ) ≤ τ ^ 121 := one_le_pow₀ hτ1
    have : (M : ℝ) < n := by rw [hnR]; linarith
    exact_mod_cast this
  have huP : 24 * ℓ ≤ P := by
    have := scale_pow hτ10 (a := 1) (b := 20) (by norm_num) (d := 1) (by norm_num) (c := 24)
      (by norm_num)
    linarith
  -- the two-band decomposition
  obtain ⟨k₁, k₂, kg, Mt, Ptot, Qtot, q, TL₁, TL₂, hPtot, hdom, hgram, hkg, hk₁, hk₂, hMt, hQtr,
    hQsq, hTL₁0, hTL₂0, hTL₁, hTL₂, hexc, hfrob⟩ :=
    twoBand_decomposition hA hdiag (B := τ ^ 28) (B₂ := τ ^ 54) (ε := 33 / 256) (s := 17 / 16)
      (u_cut := 24 * ℓ) (by positivity) (pow_le_pow_right₀ hτ1 (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) huP hM1 hPM hMn
  set T := ∑ j, cut (τ ^ 28) (hA.isHermitian.eigenvalues j) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => cut_nonneg (hA.eigenvalues_nonneg j)
  have h28 : (10 : ℝ) ^ 28 ≤ τ ^ 28 := pow_le_pow_left₀ (by norm_num) hτ10 28
  -- the giant trace
  have hTP : T ≤ 1024 / 10000 * P := by
    have h := giant_trace_mul_le_0423 hA hdiag (B := τ ^ 28) (lam := 28 * ℓ - 21)
      (by linarith) (by linarith) (by rw [Real.log_pow, hlogτ]; push_cast; linarith)
    have hl : (434 / 10 : ℝ) ≤ 28 * ℓ - 21 := by linarith
    have h2 : T * (434 / 10) ≤ T * (28 * ℓ - 21) := mul_le_mul_of_nonneg_left hl hT0
    linarith
  -- the bulk
  have hFA := bulk_sum_le hA hdiag (B := τ ^ 28) (by linarith)
  -- the light tails
  have hlogM : Real.log ((n : ℝ) / M) + 3 + P / M ≤ 240 * ℓ + 4 := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
    have h1 : Real.log ((n : ℝ) / M) ≤ Real.log n :=
      Real.log_le_log (div_pos hn0 hM0) (div_le_self hn0.le (by exact_mod_cast hM1))
    have h2 : P / M ≤ 1 := div_le_one_of_le₀ hPM hM0.le
    linarith
  have hγ2 := exp_euler_le_two
  have hTLb : ∀ (k : ℕ) (TL : ℝ), TL ≤ Real.exp Real.eulerMascheroniConstant * k *
      (Real.log ((n : ℝ) / M) + 3 + P / M) → TL ≤ 2 * k * (240 * ℓ + 4) := by
    intro k TL h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine h.trans ?_
    calc Real.exp Real.eulerMascheroniConstant * k * (Real.log ((n : ℝ) / M) + 3 + P / M)
        ≤ Real.exp Real.eulerMascheroniConstant * k * (240 * ℓ + 4) :=
          mul_le_mul_of_nonneg_left hlogM (by positivity)
      _ ≤ 2 * k * (240 * ℓ + 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ2 hk0) (by linarith)
  have hTL₁' := hTLb k₁ TL₁ hTL₁
  have hTL₂' := hTLb k₂ TL₂ hTL₂
  -- the rank of the spike
  have hrank : 1000 * ((k₁ + k₂) * (YoungDiagram.ofPartition p).rowLen 0) ≤ n := by
    have hW' : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 1019 / 250 * τ ^ 120 := by
      rw [hsqrt] at hW
      exact hW
    have h := rank_arith_0423 hτ10 hPhi hTP hk₁ hk₂ (Nat.cast_nonneg _) hW'
    rw [← hnR] at h
    exact_mod_cast h
  -- the Frobenius budget of the bulk
  set F2 := 3 * ∑ j, (hA.isHermitian.eigenvalues j -
      cut (τ ^ 28) (hA.isHermitian.eigenvalues j) - 1) ^ 2 +
    3 * (1 + 1 / (33 / 256 : ℝ)) ^ 2 * (τ ^ 54 * TL₁ + TL₂ ^ 2) with hF2def
  have hF2le : F2 ≤ (2 / 10 * τ ^ 80) ^ 2 :=
    frob_arith_0423 hτ10 (by linarith) hℓτ hPhi hTP hk₁ hk₂ hTL₂0 hTL₁' hTL₂' hFA le_rfl
  have hF20 : 0 ≤ F2 := by
    rw [hF2def]
    have : 0 ≤ ∑ j, (hA.isHermitian.eigenvalues j -
        cut (τ ^ 28) (hA.isHermitian.eigenvalues j) - 1) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    exact add_nonneg (mul_nonneg (by norm_num) this) (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (pow_nonneg hτ0.le _) hTL₁0) (sq_nonneg _)))
  have hcube' : 200 / 201 * τ ^ 80 ≤ ((999 / 1000 : ℝ) * n) ^ ((1 : ℝ) / 3) := by
    have h1 : (200 / 201 * τ ^ 80) ^ 3 ≤ (999 / 1000 : ℝ) * n := by
      rw [hnR]
      have e : (200 / 201 * τ ^ 80) ^ 3 = (200 / 201) ^ 3 * τ ^ 240 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : 200 / 201 * τ ^ 80 = ((200 / 201 * τ ^ 80) ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hF2B : √F2 ≤ (201 / 1000 : ℝ) * ((999 / 1000 : ℝ) * n) ^ ((1 : ℝ) / 3) := by
    have h1 : √F2 ≤ 2 / 10 * τ ^ 80 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hF2le
    have h2 := mul_le_mul_of_nonneg_left hcube' (by norm_num : (0 : ℝ) ≤ 201 / 1000)
    linarith
  -- the decoupling
  have hdec := decouple_step hn20 hA p hW hcol (C_sp := 491 / 100) (by norm_num)
    (fun Q hQ hQk => normImmanant_one_add_spike_le_0423 hn10 p hW hcol Q hQ hQk)
    q hPtot hdom hgram hrank hfrob hF2B
  have hlt' := key _ hdec
  rw [Finset.sum_add_distrib] at hlt'
  -- the final estimate
  have hc : 75 / √((999 / 1000 : ℝ) * n) ≤ 75 / (99 / 100 * τ ^ 120) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [Real.le_sqrt (by positivity) (by positivity), hnR]
    have e : (99 / 100 * τ ^ 120) ^ 2 = (99 / 100) ^ 2 * τ ^ 240 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hQsq' := hQsq.trans (mul_le_mul_of_nonneg_left (prefix_rhs_le_0423 hτ10 hℓ23 hℓτ hexp
    hPτ20 hTP (Nat.cast_nonneg _) hkg (Nat.cast_nonneg _)
    (by have : (Mt : ℝ) ≤ 2 * M := by exact_mod_cast hMt
        linarith)) (by norm_num))
  exact final_arith_0423 hτ10 hℓτ hP0 hPlo hTP (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk₁ hk₂
    hTL₁' hTL₂' hexc hc hF20 hF2le hQtr hQsq' hlt'

end Lieb
