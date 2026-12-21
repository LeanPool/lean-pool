/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.PermanentCap
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementBound
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.SpikeBound
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
public import LeanPool.LiebPermanentalDominance.Lieb.Assembly.HeavyLightSplit

import Mathlib.Algebra.Order.Chebyshev

/-!
# The qualitative assembly in `paper/paper.tex`

This file assembles the asymptotic proof that bounded-box partitions cannot violate permanental
dominance at large orders, and reduces the qualitative large-order theorem to
the bounded-box reduction.

The argument follows `paper/paper.tex` with two simplifications. The heavy/light split of each
spectral band
uses the pinching inequality `Q ≼ 2 Q_HH ⊕ 2 Q_LL` instead of the `ε`-weighted split, and the
heavy-row square-root sum is bounded by Cauchy–Schwarz on the heavy set. The scale is
`τ = n^{1/48}`, with six bands `(τ^{4s+4}, τ^{4s+8}]` covering the spectrum above `τ⁴`.

## Main results

* `Lieb.no_boundedBox_violation_eventually`: for every `C_box ≥ 1`, for all large `n`,
  every PSD correlation matrix and every bounded-box partition of width at most `C_box √n` satisfy
  `I_p(A) ≤ per A`.
* `Lieb.exists_normImmanant_le_permanent_of_boundedBox`: if every violation is witnessed by a
  bounded-box partition, then `I_p(A) ≤ per A` for every PSD `A` of large order and every `p`.
-/

open Finset Matrix
open scoped ComplexOrder

public section

namespace Lieb

namespace QualAssembly

/-! ### Spectral matrices `U diag(c) Uᴴ` -/

section Spectral

variable {n : ℕ}

/-- The matrix `U diag(c) Uᴴ`, written entrywise. -/
@[expose] noncomputable def specMat (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i l => ∑ j, (c j : ℂ) * (U i j * star (U l j))

theorem specMat_apply (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℝ) (i l : Fin n) :
    specMat U c i l = ∑ j, (c j : ℂ) * (U i j * star (U l j)) := rfl

theorem specMat_eq (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℝ) :
    specMat U c = U * Matrix.diagonal (fun j => (c j : ℂ)) * Uᴴ := by
  ext i l
  simp only [specMat_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem specMat_add (U : Matrix (Fin n) (Fin n) ℂ) (c d : Fin n → ℝ) :
    specMat U (c + d) = specMat U c + specMat U d := by
  ext i l
  simp only [specMat_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib]

theorem specMat_sub (U : Matrix (Fin n) (Fin n) ℂ) (c d : Fin n → ℝ) :
    specMat U (c - d) = specMat U c - specMat U d := by
  ext i l
  simp only [specMat_apply, Matrix.sub_apply, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib]

theorem specMat_sum {ι : Type*} (U : Matrix (Fin n) (Fin n) ℂ) (t : Finset ι)
    (c : ι → Fin n → ℝ) :
    specMat U (∑ s ∈ t, c s) = ∑ s ∈ t, specMat U (c s) := by
  ext i l
  simp only [specMat_apply, Matrix.sum_apply, Finset.sum_apply, Complex.ofReal_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem specMat_posSemidef (U : Matrix (Fin n) (Fin n) ℂ) {c : Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) : (specMat U c).PosSemidef := by
  rw [specMat_eq]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  refine Matrix.posSemidef_diagonal_iff.2 fun j => ?_
  exact Complex.zero_le_real.2 (hc j)

theorem specMat_sub_posSemidef (U : Matrix (Fin n) (Fin n) ℂ) {c d : Fin n → ℝ}
    (hcd : ∀ j, c j ≤ d j) : (specMat U d - specMat U c).PosSemidef := by
  rw [← specMat_sub]
  exact specMat_posSemidef U fun j => sub_nonneg.2 (hcd j)

theorem specMat_const (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (b : ℝ) :
    specMat U (fun _ => b) = (b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [specMat_eq]
  have : Matrix.diagonal (fun _ : Fin n => (b : ℂ)) = (b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

theorem specMat_trace (U : Matrix (Fin n) (Fin n) ℂ) (hU' : Uᴴ * U = 1) (c : Fin n → ℝ) :
    (specMat U c).trace = ∑ j, (c j : ℂ) := by
  rw [specMat_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul,
    Matrix.trace_diagonal]

theorem sum_norm_sq_eq_trace_re (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ l, ‖M i l‖ ^ 2 = (M * Mᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem specMat_frob (U : Matrix (Fin n) (Fin n) ℂ) (hU' : Uᴴ * U = 1) (c : Fin n → ℝ) :
    ∑ i, ∑ l, ‖specMat U c i l‖ ^ 2 = ∑ j, c j ^ 2 := by
  rw [sum_norm_sq_eq_trace_re]
  have hD : (Matrix.diagonal (fun j => (c j : ℂ)))ᴴ = Matrix.diagonal (fun j => (c j : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    simp
  have h : specMat U c * (specMat U c)ᴴ = specMat U (fun j => c j ^ 2) := by
    rw [specMat_eq, specMat_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD]
    have hDD : Matrix.diagonal (fun j => (c j : ℂ)) * Matrix.diagonal (fun j => (c j : ℂ)) =
        Matrix.diagonal (fun j => ((c j ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      push_cast
      ring
    calc U * Matrix.diagonal (fun j => (c j : ℂ)) * Uᴴ *
          (U * (Matrix.diagonal (fun j => (c j : ℂ)) * Uᴴ))
        = U * Matrix.diagonal (fun j => (c j : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun j => (c j : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => ((c j ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [hU', Matrix.mul_one, Matrix.mul_assoc U, hDD]
  rw [h, specMat_trace U hU', Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- Entrywise Gram form of `specMat` for nonnegative weights. -/
theorem specMat_gram (U : Matrix (Fin n) (Fin n) ℂ) {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j)
    (i l : Fin n) :
    specMat U c i l =
      ∑ j, ((Real.sqrt (c j) : ℂ) * U i j) * star ((Real.sqrt (c j) : ℂ) * U l j) := by
  rw [specMat_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (Real.sqrt (c j) : ℂ) * (Real.sqrt (c j) : ℂ) = (c j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc j)]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← hs]
  ring

end Spectral


/-! ### Generic matrix lemmas -/

section Generic

variable {n : ℕ}

/-- A Gram representation over a finite index type, supported on `{x // p x}`, can be reindexed
to `Fin (card {x // p x})`. -/
theorem exists_fin_gram_of_support {X : Type*} [Fintype X] (w : Fin n → X → ℂ) (p : X → Prop)
    [DecidablePred p] (hw : ∀ i x, ¬ p x → w i x = 0) :
    ∃ q : Fin n → Fin (Fintype.card {x // p x}) → ℂ,
      ∀ i l, ∑ x, w i x * star (w l x) = ∑ r, q i r * star (q l r) := by
  refine ⟨fun i r => w i ((Fintype.equivFin {x // p x}).symm r).1, fun i l => ?_⟩
  have h1 : ∑ r, w i ((Fintype.equivFin {x // p x}).symm r).1 *
      star (w l ((Fintype.equivFin {x // p x}).symm r).1) =
      ∑ y : {x // p x}, w i y.1 * star (w l y.1) :=
    Equiv.sum_comp (Fintype.equivFin {x // p x}).symm
      (fun y : {x // p x} => w i y.1 * star (w l y.1))
  rw [h1, ← Fintype.sum_subtype_add_sum_subtype p (fun x => w i x * star (w l x))]
  have h0 : ∑ x : {x // ¬ p x}, w i x.1 * star (w l x.1) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hw i x.1 x.2, zero_mul]
  rw [h0, add_zero]

/-- The pinching inequality `Q ≼ 2 Q_HH ⊕ 2 Q_LL`. -/
theorem posSemidef_pinch {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (H : Finset (Fin n)) :
    ((2 : ℂ) • blockRestrict H Q + (2 : ℂ) • blockRestrict Hᶜ Q - Q).PosSemidef := by
  let d : Fin n → ℂ := fun i => if i ∈ H then 1 else -1
  have hEq : (2 : ℂ) • blockRestrict H Q + (2 : ℂ) • blockRestrict Hᶜ Q - Q =
      (Matrix.diagonal d)ᴴ * Q * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      blockRestrict_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply, Finset.mem_compl, d]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp [hi, hj] <;> ring
  rw [hEq]
  exact hQ.conjTranspose_mul_mul_same _

/-- Frobenius bound for the doubled light block. -/
theorem frob_two_blockRestrict_le {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) {b : ℝ}
    (hb : ((b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef) (L : Finset (Fin n)) :
    ∑ i, ∑ j, ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2 ≤ 4 * (b * ∑ j ∈ L, (Q j j).re) := by
  have h1 : ∀ i j, j ∈ L → ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2 ≤ 4 * ‖Q i j‖ ^ 2 := by
    intro i j hj
    simp only [Matrix.smul_apply, smul_eq_mul, blockRestrict_apply]
    by_cases hi : i ∈ L
    · simp only [hi, hj, and_self, ↓reduceIte, norm_mul, mul_pow]
      norm_num
    · simp [hi]
  have h2 : ∀ j, ∑ i, ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2 ≤
      if j ∈ L then 4 * (b * (Q j j).re) else 0 := by
    intro j
    by_cases hj : j ∈ L
    · simp only [hj, ↓reduceIte]
      calc ∑ i, ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2 ≤ ∑ i, 4 * ‖Q i j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => h1 i j hj
        _ = 4 * ∑ i, ‖Q i j‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 4 * (b * (Q j j).re) :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_col_le hQ hb j) (by norm_num)
    · simp only [hj, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      simp [hj]
  calc ∑ i, ∑ j, ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2
      = ∑ j, ∑ i, ‖((2 : ℂ) • blockRestrict L Q) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, if j ∈ L then 4 * (b * (Q j j).re) else 0 := Finset.sum_le_sum fun j _ => h2 j
    _ = ∑ j ∈ L, 4 * (b * (Q j j).re) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = 4 * (b * ∑ j ∈ L, (Q j j).re) := by rw [← Finset.mul_sum, ← Finset.mul_sum]

theorem sum_comp_le_of_injective {N : ℕ} (e : Fin N → Fin n) (he : Function.Injective e)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ a, f (e a) ≤ ∑ i, f i := by
  have h := Finset.sum_map Finset.univ ⟨e, he⟩ f
  simp only [Function.Embedding.coeFn_mk] at h
  rw [← h]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- The heavy set of a band: at most `P / u₀` indices, outside of which the diagonal mass is
controlled by the rank. -/
theorem exists_heavy_set {k : ℕ} {A Q : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hAQ : (A - Q).PosSemidef) {U : Matrix (Fin n) (Fin k) ℂ}
    (hQU : Q = U * Uᴴ) {u₀ : ℝ} (hu : 2 ≤ u₀) (hP : u₀ ^ 2 ≤ Real.log A.permanent.re) :
    ∃ H : Finset (Fin n), (H.card : ℝ) ≤ Real.log A.permanent.re / u₀ ∧
      ∑ i ∈ Hᶜ, (Q i i).re ≤ Real.exp (1 + Real.eulerMascheroniConstant) * k *
          (3 * Real.exp u₀ / u₀ + Real.exp 1 * (1 + Real.log n)) := by
  classical
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -(Q i i).re) with hσdef
  have hmono := Tuple.monotone_sort (fun i => -(Q i i).re)
  have hanti : Antitone fun m => (Q (σ m) (σ m)).re := by
    have := hmono.neg
    simpa [Function.comp_def] using this
  obtain ⟨h1, h2⟩ := heavyLight_card_and_tail_le hA hdiag hAQ hQU σ hanti hu hP
  set M := ⌊Real.log A.permanent.re / u₀⌋₊
  refine ⟨(Finset.univ.filter fun m : Fin n => (m : ℕ) < M).map σ.toEmbedding, h1, ?_⟩
  refine le_trans (le_of_eq ?_) h2
  have hmem : ∀ m : Fin n, σ m ∈ (Finset.univ.filter fun m : Fin n => (m : ℕ) < M).map
      σ.toEmbedding ↔ (m : ℕ) < M := by
    intro m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨m', hm', he⟩
      rwa [σ.injective he] at hm'
    · intro hm
      exact ⟨m, hm, rfl⟩
  have e1 : ∑ i ∈ ((Finset.univ.filter fun m : Fin n => (m : ℕ) < M).map σ.toEmbedding)ᶜ,
      (Q i i).re = ∑ i, if i ∈ ((Finset.univ.filter fun m : Fin n => (m : ℕ) < M).map
        σ.toEmbedding)ᶜ then (Q i i).re else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, ← Equiv.sum_comp σ (fun i => if i ∈ ((Finset.univ.filter fun m : Fin n =>
    (m : ℕ) < M).map σ.toEmbedding)ᶜ then (Q i i).re else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mem_compl, hmem, not_lt]

/-- **Bulk bound after correlation normalization.** Let `P ≽ 0`, `w ≥ 1`, and let `Y` be the
congruence `D_w^{1/2} P D_w^{1/2}`. Fill the diagonal of `P` up to `max(P_ii, 1)`, normalize to a
correlation matrix, and apply a derangement-type bound `hder` on the principal block indexed by
the injection `e`. -/
theorem normImmanant_weighted_submatrix_le {N : ℕ} (β : Nat.Partition N)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (w g : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hg : ∀ i, w i * max (P i i).re 1 ≤ Real.exp (g i))
    (e : Fin N → Fin n) (he : Function.Injective e) {B c F : ℝ} (hc : 0 ≤ c) (hF0 : 0 ≤ F)
    (hF : ∑ i, ∑ j, (if i = j then 0 else ‖P i j‖ ^ 2) ≤ F ^ 2) (hFB : F ≤ B)
    (hder : ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) → frobNorm E ≤ B →
        (normImmanant β (1 + E)).re ≤ Real.exp (c * frobNorm E ^ 2)) :
    (normImmanant β ((Matrix.of fun i j => ((√(w i) * √(w j) : ℝ) : ℂ) * P i j).submatrix
      e e)).re ≤ Real.exp (∑ i, g i + c * F ^ 2) := by
  classical
  set D : Fin n → ℝ := fun i => (P i i).re with hD
  set m : Fin n → ℝ := fun i => max (D i) 1 with hm
  have hm1 : ∀ i, 1 ≤ m i := fun i => le_max_right _ _
  have hm0 : ∀ i, 0 < m i := fun i => lt_of_lt_of_le one_pos (hm1 i)
  have hmD : ∀ i, 0 ≤ m i - D i := fun i => sub_nonneg.2 (le_max_left _ _)
  have hPii : ∀ i, P i i = (D i : ℂ) := fun i =>
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hP.diag_nonneg (i := i))
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw i)
  have hsw : ∀ i, √(w i) * √(w i) = w i := fun i => Real.mul_self_sqrt (hw0 i)
  have hsm : ∀ i, √(m i) * √(m i) = m i := fun i => Real.mul_self_sqrt (hm0 i).le
  have hsm0 : ∀ i, 0 < √(m i) := fun i => Real.sqrt_pos.2 (hm0 i)
  -- the filled matrix
  set Ph : Matrix (Fin n) (Fin n) ℂ :=
    P + Matrix.diagonal (fun i => ((m i - D i : ℝ) : ℂ)) with hPh_def
  have hPh : Ph.PosSemidef :=
    hP.add (Matrix.posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (hmD i))
  have hPhii : ∀ i, Ph i i = (m i : ℂ) := fun i => by
    simp only [hPh_def, Matrix.add_apply, Matrix.diagonal_apply_eq, hPii]
    push_cast
    ring
  have hPhij : ∀ i j, i ≠ j → Ph i j = P i j := fun i j hij => by
    simp [hPh_def, Matrix.diagonal_apply_ne _ hij]
  -- the correlation matrix
  set r : Fin n → ℂ := fun i => (((√(m i))⁻¹ : ℝ) : ℂ) with hr
  set Pc : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal r * Ph * Matrix.diagonal r with hPc_def
  have hPc_apply : ∀ i j, Pc i j = r i * Ph i j * r j := fun i j => by
    simp [hPc_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hPc : Pc.PosSemidef := by
    have hstar : Matrix.diagonal r = (Matrix.diagonal r)ᴴ := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp [hr]
    have h := hPh.mul_mul_conjTranspose_same (Matrix.diagonal r)
    rwa [← hstar] at h
  have hPcii : ∀ i, Pc i i = 1 := fun i => by
    rw [hPc_apply, hPhii]
    simp only [hr]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have h0 : √(m i) ≠ 0 := (hsm0 i).ne'
    have h1 : (√(m i))⁻¹ * m i * (√(m i))⁻¹ = 1 := by
      calc (√(m i))⁻¹ * m i * (√(m i))⁻¹ = (√(m i))⁻¹ * (√(m i) * √(m i)) * (√(m i))⁻¹ := by
            rw [hsm i]
        _ = 1 := by field_simp
    rw [h1, Complex.ofReal_one]
  have hPcij : ∀ i j, i ≠ j → ‖Pc i j‖ ≤ ‖P i j‖ := fun i j hij => by
    rw [hPc_apply, hPhij i j hij, norm_mul, norm_mul]
    have hri : ‖r i‖ ≤ 1 := by
      simp only [hr, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (inv_nonneg.2 (hsm0 i).le)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (hm1 i))
    have hrj : ‖r j‖ ≤ 1 := by
      simp only [hr, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (inv_nonneg.2 (hsm0 j).le)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (hm1 j))
    calc ‖r i‖ * ‖P i j‖ * ‖r j‖ ≤ 1 * ‖P i j‖ * 1 := by
          gcongr
      _ = ‖P i j‖ := by ring
  -- the weighted matrices
  set Y : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ((√(w i) * √(w j) : ℝ) : ℂ) * P i j with hY_def
  set Yh : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ((√(w i) * √(w j) : ℝ) : ℂ) * Ph i j with hYh_def
  set sw : Fin n → ℂ := fun i => ((√(w i) : ℝ) : ℂ) with hsw_def
  have hswstar : Matrix.diagonal sw = (Matrix.diagonal sw)ᴴ := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [hsw_def]
  have hY : Y.PosSemidef := by
    have h := hP.mul_mul_conjTranspose_same (Matrix.diagonal sw)
    rw [← hswstar] at h
    convert h using 1
    ext i j
    simp [hY_def, Matrix.diagonal_mul, Matrix.mul_diagonal, hsw_def]
    ring
  have hYYh : (Yh - Y).PosSemidef := by
    have h : Yh - Y = Matrix.diagonal (fun i => ((w i * (m i - D i) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [hYh_def, hY_def, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply_eq,
          hPh_def, Matrix.add_apply]
        rw [hsw i]
        push_cast
        ring
      · simp [hYh_def, hY_def, hPh_def, Matrix.diagonal_apply_ne _ hij]
    rw [h]
    exact Matrix.posSemidef_diagonal_iff.2 fun i =>
      Complex.zero_le_real.2 (mul_nonneg (hw0 i) (hmD i))
  -- the factorization of `Yh` through `Pc`
  set t : Fin N → ℂ := fun a => ((√(w (e a)) * √(m (e a)) : ℝ) : ℂ) with ht
  have hYh_eq : Yh.submatrix e e =
      Matrix.diagonal t * Pc.submatrix e e * Matrix.diagonal (star t) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.star_apply, hYh_def, Matrix.of_apply, ht, hPc_apply, hr, Complex.star_def,
      Complex.conj_ofReal]
    have ha : √(m (e a)) ≠ 0 := (hsm0 _).ne'
    have hb : √(m (e b)) ≠ 0 := (hsm0 _).ne'
    push_cast
    field_simp
  have hprod : ∏ a, t a * star (t a) = ((∏ a, (w (e a) * m (e a)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [ht, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc √(w (e a)) * √(m (e a)) * (√(w (e a)) * √(m (e a)))
        = (√(w (e a)) * √(w (e a))) * (√(m (e a)) * √(m (e a))) := by ring
      _ = w (e a) * m (e a) := by rw [hsw, hsm]
  -- the derangement input
  set E : Matrix (Fin N) (Fin N) ℂ := Pc.submatrix e e - 1 with hE_def
  have hE1 : 1 + E = Pc.submatrix e e := by rw [hE_def]; abel
  have hEdiag : ∀ a, E a a = 0 := fun a => by
    simp [hE_def, hPcii]
  set f2 : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else ‖P i j‖ ^ 2 with hf2
  have hf2nn : ∀ i j, 0 ≤ f2 i j := fun i j => by
    simp only [hf2]
    split_ifs <;> positivity
  have hEfrob : frobNorm E ≤ F := by
    have hterm : ∀ a b, ‖E a b‖ ^ 2 ≤ f2 (e a) (e b) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp [hEdiag, hf2]
      · have hne : e a ≠ e b := fun h => hab (he h)
        simp only [hE_def, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply_ne hab,
          sub_zero, hf2, hne, ↓reduceIte]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPcij _ _ hne) 2
    have hsum : ∑ a, ∑ b, ‖E a b‖ ^ 2 ≤ F ^ 2 := by
      calc ∑ a, ∑ b, ‖E a b‖ ^ 2
          ≤ ∑ a, ∑ b, f2 (e a) (e b) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
        _ ≤ ∑ a, ∑ j, f2 (e a) j :=
            Finset.sum_le_sum fun a _ => sum_comp_le_of_injective e he (f2 (e a)) (hf2nn _)
        _ ≤ ∑ i, ∑ j, f2 i j :=
            sum_comp_le_of_injective e he (fun i => ∑ j, f2 i j)
              fun i => Finset.sum_nonneg fun j _ => hf2nn i j
        _ ≤ F ^ 2 := hF
    calc frobNorm E = √(∑ a, ∑ b, ‖E a b‖ ^ 2) := rfl
      _ ≤ √(F ^ 2) := Real.sqrt_le_sqrt hsum
      _ = F := Real.sqrt_sq hF0
  have hfrob0 : 0 ≤ frobNorm E := Real.sqrt_nonneg _
  have hcorr : (normImmanant β (Pc.submatrix e e)).re ≤ Real.exp (c * F ^ 2) := by
    rw [← hE1]
    refine (hder E hEdiag (hEfrob.trans hFB)).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfrob0 hEfrob 2) hc
  -- assemble
  have hmono : (normImmanant β (Y.submatrix e e)).re ≤ (normImmanant β (Yh.submatrix e e)).re := by
    refine normImmanant_mono_of_le β (hY.submatrix e) ?_
    have h : Yh.submatrix e e - Y.submatrix e e = (Yh - Y).submatrix e e := by
      ext a b
      simp
    rw [h]
    exact hYYh.submatrix e
  have hprod_le : ∏ a, (w (e a) * m (e a)) ≤ Real.exp (∑ i, g i) := by
    calc ∏ a, (w (e a) * m (e a)) ≤ ∏ a, Real.exp (g (e a)) :=
          Finset.prod_le_prod₀ (fun a _ => mul_nonneg (hw0 _) (hm0 _).le) fun a _ => hg (e a)
      _ = Real.exp (∑ a, g (e a)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ i, g i) := by
          refine Real.exp_le_exp.2 (sum_comp_le_of_injective e he g fun i => ?_)
          have h1 : 1 ≤ w i * m i := one_le_mul_of_one_le_of_one_le (hw i) (hm1 i)
          exact Real.one_le_exp_iff.1 (h1.trans (hg i))
  refine hmono.trans ?_
  rw [hYh_eq, normImmanant_diagonal_mul_mul_diagonal, hprod, Complex.re_ofReal_mul,
    Real.exp_add]
  have hI0 : 0 ≤ (normImmanant β (Pc.submatrix e e)).re :=
    normImmanant_nonneg_of_posSemidef β (hPc.submatrix e)
  calc (∏ a, (w (e a) * m (e a))) * (normImmanant β (Pc.submatrix e e)).re
      ≤ Real.exp (∑ i, g i) * Real.exp (c * F ^ 2) :=
        mul_le_mul hprod_le hcorr hI0 (Real.exp_pos _).le

/-- **Step 1 arithmetic.** If the derangement bound applies whenever `F ≤ B` and the permanent
dominates `(47/4000) min(2F², F)`, then the permanent is at least `(47/4000) B`. -/
theorem step1_real {F P cd s B : ℝ} (hF : 0 ≤ F) (hs : 0 < s) (hB : 1 / 2 ≤ B)
    (h1 : cd / s ≤ 47 / 2000) (h2 : cd * B ≤ 47 / 4000 * s)
    (hP : 47 / 4000 * min (2 * F ^ 2) F ≤ P) (hder : F ≤ B → P < cd / s * F ^ 2) :
    47 / 4000 * B ≤ P := by
  have hcd : 0 ≤ cd / s ∨ cd / s < 0 := le_or_gt 0 (cd / s)
  by_cases hFB : F ≤ B
  · exfalso
    have h := hder hFB
    rcases le_or_gt F (1 / 2) with hF2 | hF2
    · have hmin : min (2 * F ^ 2) F = 2 * F ^ 2 := min_eq_left (by nlinarith)
      rw [hmin] at hP
      have : cd / s * F ^ 2 ≤ 47 / 2000 * F ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg F)
      nlinarith
    · have hmin : min (2 * F ^ 2) F = F := min_eq_right (by nlinarith)
      rw [hmin] at hP
      have hcdF : cd / s * F ^ 2 ≤ 47 / 4000 * F := by
        have hs' : cd / s * F ^ 2 = (cd * F) / s * F := by ring
        rw [hs']
        have : (cd * F) / s ≤ 47 / 4000 := by
          rw [div_le_iff₀ hs]
          rcases hcd with hcd | hcd
          · have hcd0 : 0 ≤ cd := by
              have := mul_nonneg hcd hs.le
              rwa [div_mul_cancel₀ _ hs.ne'] at this
            nlinarith
          · have hcd0 : cd < 0 := by
              have := mul_neg_of_neg_of_pos hcd hs
              rwa [div_mul_cancel₀ _ hs.ne'] at this
            nlinarith
        exact mul_le_mul_of_nonneg_right this hF
      linarith
  · replace hFB := not_le.1 hFB
    have hmin : min (2 * F ^ 2) F = F := min_eq_right (by nlinarith)
    rw [hmin] at hP
    linarith

end Generic

/-! ### Scalar helpers for the spectral bands -/

section Scalar

/-- `cut t x = x` if `t < x` and `0` otherwise. -/
@[expose] noncomputable def cut (t x : ℝ) : ℝ := if t < x then x else 0

theorem cut_nonneg {t x : ℝ} (hx : 0 ≤ x) : 0 ≤ cut t x := by
  unfold cut; split_ifs <;> linarith

theorem cut_le_self {t x : ℝ} (hx : 0 ≤ x) : cut t x ≤ x := by
  unfold cut; split_ifs <;> linarith

theorem cut_eq_zero {t x : ℝ} (h : x ≤ t) : cut t x = 0 := by
  unfold cut; simp [not_lt.2 h]

theorem cut_anti {t t' x : ℝ} (htt' : t ≤ t') (hx : 0 ≤ x) : cut t' x ≤ cut t x := by
  unfold cut; split_ifs with h1 h2 <;> linarith

/-- Properties of a band weight `cut t x - cut t' x`, for `0 ≤ t ≤ t'` and `0 ≤ x`. -/
theorem band_props {t t' x : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (hx : 0 ≤ x) :
    0 ≤ cut t x - cut t' x ∧ cut t x - cut t' x ≤ x ∧ cut t x - cut t' x ≤ t' ∧
      (cut t x - cut t' x ≠ 0 → t ≤ cut t x - cut t' x) := by
  unfold cut
  by_cases h1 : t < x
  · by_cases h2 : t' < x
    · simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
        and_true]
      exact ⟨le_rfl, hx, by linarith⟩
    · simp only [h1, h2, ↓reduceIte, sub_zero]
      exact ⟨hx, le_rfl, not_lt.1 h2, fun _ => h1.le⟩
  · have h2 : ¬ t' < x := fun h => h1 (lt_of_le_of_lt htt' h)
    simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
    exact ⟨le_rfl, hx, by linarith⟩

theorem bulk_pointwise {a x : ℝ} (ha : 8 ≤ a) (hx : 0 ≤ x) :
    (x - cut a x - 1) ^ 2 ≤ (if x ≤ 8 then (x - 1) ^ 2 else 0) +
      2 * a * (if 2 * 2 < x then x - 2 * 2 else 0) + cut a x / a := by
  have ha0 : 0 < a := by linarith
  unfold cut
  by_cases hax : a < x
  · have h8 : ¬ x ≤ 8 := by linarith
    have h4 : (2 : ℝ) * 2 < x := by linarith
    simp only [hax, h8, h4, ↓reduceIte, sub_self, zero_sub]
    have hxa : 1 ≤ x / a := (one_le_div ha0).2 hax.le
    have : 0 ≤ 2 * a * (x - 2 * 2) := by nlinarith
    nlinarith
  · simp only [hax, ↓reduceIte, sub_zero, zero_div, add_zero]
    have hxa : x ≤ a := not_lt.1 hax
    by_cases h8 : x ≤ 8
    · simp only [h8, ↓reduceIte]
      split_ifs <;> nlinarith
    · have h4 : (2 : ℝ) * 2 < x := by linarith
      simp only [h8, h4, ↓reduceIte, zero_add]
      nlinarith

theorem cut_le_two_tail {a x : ℝ} (ha : 0 ≤ a) :
    cut a x ≤ 2 * (if 2 * (a / 4) < x then x - 2 * (a / 4) else 0) := by
  unfold cut
  split_ifs with h1 h2 <;> linarith

theorem norm_add_sum_sq_le {J : ℕ} (x : ℂ) (y : Fin J → ℂ) :
    ‖x + ∑ s, y s‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * J * ∑ s, ‖y s‖ ^ 2 := by
  have h1 : ‖x + ∑ s, y s‖ ≤ ‖x‖ + ∑ s, ‖y s‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
  have h2 : (∑ s, ‖y s‖) ^ 2 ≤ J * ∑ s, ‖y s‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin J))) (f := fun s => ‖y s‖)
    simpa using this
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ∑ s, ‖y s‖)]

end Scalar

/-! ### The spectral band decomposition -/

section Bands

variable {n : ℕ}

theorem posSemidef_diag_re_nonneg {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (i : Fin n) :
    0 ≤ (M i i).re :=
  (Complex.nonneg_iff.1 (hM.diag_nonneg (i := i))).1

theorem gram_two (x y : ℂ) :
    (((√2 : ℝ) : ℂ) * x) * star (((√2 : ℝ) : ℂ) * y) = 2 * (x * star y) := by
  have hs : star ((√2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [star_mul', hs]
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination (x * star y) * h2

private theorem upper_tail_trace_bound {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {u₀ τ : ℝ}
    (hτ0 : 1029 ≤ τ) (hlogτ : Real.log τ = u₀) (hτ4 : 8 ≤ τ ^ 4)
    (hτ4pos : 0 < τ ^ 4) (hu0pos : 0 < u₀) :
    let P := Real.log A.permanent.re
    let ev := hA.isHermitian.eigenvalues
    let TG := ∑ j, cut (τ ^ 4) (ev j)
    TG ≤ 12 * P / u₀ := by
  intro P ev TG
  have hL : (1 : ℝ) < τ ^ 4 / 4 := by linarith
  have h := log_permanent_ge_upper_tail hA hdiag hL
  set S := ∑ j, (if 2 * (τ ^ 4 / 4) < ev j then ev j - 2 * (τ ^ 4 / 4) else 0) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by split_ifs <;> linarith
  have hlog : 2 * u₀ ≤ Real.log (1 + (8 / 1029 : ℝ) * (τ ^ 4 / 4 - 1)) := by
    have h1 : τ ^ 2 ≤ 1 + (8 / 1029 : ℝ) * (τ ^ 4 / 4 - 1) := by
      have : (1029 : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) hτ0 2
      nlinarith
    calc 2 * u₀ = Real.log (τ ^ 2) := by rw [Real.log_pow, hlogτ]; push_cast; ring
      _ ≤ _ := Real.log_le_log (by positivity) h1
  have hTS : TG ≤ 2 * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cut_le_two_tail hτ4pos.le
  have hSP : u₀ * S ≤ 6 * P := by
    have := mul_le_mul_of_nonneg_right hlog hS0
    nlinarith
  rw [le_div_iff₀ hu0pos]
  nlinarith

private theorem exists_specMat_gram_of_support (U : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ∃ V : Matrix (Fin n) (Fin (Fintype.card {j // c j ≠ 0})) ℂ, specMat U c = V * Vᴴ := by
  classical
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support
    (fun i j => ((√(c j) : ℝ) : ℂ) * U i j) (fun j => c j ≠ 0)
    (fun i j hj => by
      simp only [not_not] at hj
      simp [hj])
  refine ⟨Matrix.of q, ?_⟩
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← hq i l]
  exact specMat_gram U hc i l

private theorem light_band_diagonal_excess {A Ab Ptot : Matrix (Fin n) (Fin n) ℂ}
    {Qb Q2 : Fin 6 → Matrix (Fin n) (Fin n) ℂ} {H : Fin 6 → Finset (Fin n)} {bound : ℝ}
    (hAdec : A = Ab + ∑ s, Qb s) (hPtot : Ptot = Ab + ∑ s, Q2 s)
    (hQ2 : Q2 = fun s => (2 : ℂ) • blockRestrict (H s)ᶜ (Qb s))
    (hdiag : ∀ i, A i i = 1) (hQb_psd : ∀ s, (Qb s).PosSemidef)
    (hTL : ∀ s, ∑ i ∈ (H s)ᶜ, (Qb s i i).re ≤ bound) :
    ∑ i, max ((Ptot i i).re - 1) 0 ≤ 6 * bound := by
  classical
  have hpt : ∀ i, max ((Ptot i i).re - 1) 0 ≤
      ∑ s, (if i ∈ (H s)ᶜ then (Qb s i i).re else 0) := by
    intro i
    have hA1 : (A i i).re = (Ab i i).re + ∑ s, (Qb s i i).re := by
      conv_lhs => rw [hAdec]
      rw [Matrix.add_apply, Complex.add_re, Matrix.sum_apply, Complex.re_sum]
    have hP1 : (Ptot i i).re = (Ab i i).re +
        ∑ s, (if i ∈ (H s)ᶜ then 2 * (Qb s i i).re else 0) := by
      rw [hPtot, Matrix.add_apply, Complex.add_re, Matrix.sum_apply, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hQ2, Matrix.smul_apply, smul_eq_mul, blockRestrict_apply, and_self]
      split_ifs <;> simp
    rw [hdiag i, Complex.one_re] at hA1
    refine max_le ?_ (Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact posSemidef_diag_re_nonneg (hQb_psd s) i
      · exact le_rfl)
    have : ∑ s, (if i ∈ (H s)ᶜ then 2 * (Qb s i i).re else 0) - ∑ s, (Qb s i i).re ≤
        ∑ s, (if i ∈ (H s)ᶜ then (Qb s i i).re else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have := posSemidef_diag_re_nonneg (hQb_psd s) i
      split_ifs <;> linarith
    linarith
  calc ∑ i, max ((Ptot i i).re - 1) 0
      ≤ ∑ i, ∑ s, (if i ∈ (H s)ᶜ then (Qb s i i).re else 0) := Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ s, ∑ i ∈ (H s)ᶜ, (Qb s i i).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ _s : Fin 6, bound := Finset.sum_le_sum fun s _ => hTL s
    _ = 6 * (bound) := by simp

private theorem light_band_offDiag_frob {A U : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {τ bound : ℝ}
    (hτ4 : 8 ≤ τ ^ 4) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    {Ptot : Matrix (Fin n) (Fin n) ℂ} {Qb : Fin 6 → Matrix (Fin n) (Fin n) ℂ}
    {H : Fin 6 → Finset (Fin n)} {a : Fin 6 → ℝ}
    (hQb_psd : ∀ s, (Qb s).PosSemidef)
    (hQop : ∀ s, ((a s : ℂ) • 1 - Qb s).PosSemidef)
    (hTLa : ∀ s, a s * ∑ i ∈ (H s)ᶜ, (Qb s i i).re ≤ bound) :
    let P := Real.log A.permanent.re
    let ev := hA.isHermitian.eigenvalues
    let TG := ∑ j, cut (τ ^ 4) (ev j)
    let cbulk := fun j => ev j - cut (τ ^ 4) (ev j)
    let Ab := specMat U cbulk
    let Q2 := fun s => (2 : ℂ) • blockRestrict (H s)ᶜ (Qb s)
    Ptot = Ab + ∑ s, Q2 s →
      ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
        2 * ((1 + max 1 ((8 - 1) ^ 2)) / (47 / 2000 : ℝ) * P +
          2 * τ ^ 4 * (12 * P / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) + TG / τ ^ 4) +
        2 * 6 * (6 * (4 * bound)) := by
  classical
  intro P ev TG cbulk Ab Q2 hPtot
  have hev0 : ∀ j, 0 ≤ ev j := hA.eigenvalues_nonneg
  set c1 : Fin n → ℝ := cbulk - fun _ => (1 : ℝ) with hc1
  have hAb1 : Ab - 1 = specMat U c1 := by
    rw [specMat_sub, specMat_const U hU 1, Complex.ofReal_one, one_smul]
  have hAbfrob : ∑ i, ∑ j, ‖(Ab - 1) i j‖ ^ 2 ≤
      (1 + max 1 ((8 - 1) ^ 2)) / (47 / 2000 : ℝ) * P +
        2 * τ ^ 4 * (12 * P / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) + TG / τ ^ 4 := by
    rw [hAb1, specMat_frob U hU']
    have hpw : ∀ j, c1 j ^ 2 ≤
        (if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) +
          2 * τ ^ 4 * (if 2 * 2 < ev j then ev j - 2 * 2 else 0) + cut (τ ^ 4) (ev j) / τ ^ 4 :=
      fun j => bulk_pointwise hτ4 (hev0 j)
    have hbulk := log_permanent_ge_bulk hA hdiag (M := 8) (by norm_num)
    have hL2 : (1 : ℝ) < 2 := by norm_num
    have htail := log_permanent_ge_upper_tail hA hdiag hL2
    have hc0 : 0 < Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := Real.log_pos (by norm_num)
    set T4 := ∑ j, (if 2 * 2 < ev j then ev j - 2 * 2 else 0) with hT4
    have hT4le : T4 ≤ 12 * P / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) := by
      rw [le_div_iff₀ hc0]
      linarith
    calc ∑ j, c1 j ^ 2
        ≤ ∑ j, ((if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) +
          2 * τ ^ 4 * (if 2 * 2 < ev j then ev j - 2 * 2 else 0) +
            cut (τ ^ 4) (ev j) / τ ^ 4) := Finset.sum_le_sum fun j _ => hpw j
      _ = ∑ j, (if ev j ≤ 8 then (ev j - 1) ^ 2 else 0) + 2 * τ ^ 4 * T4 + TG / τ ^ 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_div]
      _ ≤ _ := by gcongr
  have hQ2frob : ∀ s, ∑ i, ∑ j, ‖Q2 s i j‖ ^ 2 ≤ 4 * (bound) := by
    intro s
    refine (frob_two_blockRestrict_le (hQb_psd s) (hQop s) (H s)ᶜ).trans ?_
    linarith [hTLa s]
  have hentry : ∀ i j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
      2 * ‖(Ab - 1) i j‖ ^ 2 + 2 * 6 * ∑ s, ‖Q2 s i j‖ ^ 2 := by
    intro i j
    split_ifs with hij
    · positivity
    · have h := norm_add_sum_sq_le ((Ab - 1) i j) (fun s => Q2 s i j)
      have he : (Ab - 1) i j + ∑ s, Q2 s i j = Ptot i j := by
        rw [hPtot, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero,
          Matrix.sum_apply]
      rw [he] at h
      exact_mod_cast h
  calc ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2)
      ≤ ∑ i, ∑ j, (2 * ‖(Ab - 1) i j‖ ^ 2 + 2 * 6 * ∑ s, ‖Q2 s i j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = 2 * ∑ i, ∑ j, ‖(Ab - 1) i j‖ ^ 2 + 2 * 6 * ∑ s, ∑ i, ∑ j, ‖Q2 s i j‖ ^ 2 := by
        have hswap : ∑ i, ∑ j, ∑ s, ‖Q2 s i j‖ ^ 2 = ∑ s, ∑ i, ∑ j, ‖Q2 s i j‖ ^ 2 :=
          (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
        rw [← hswap]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        calc ∑ s, ∑ i, ∑ j, ‖Q2 s i j‖ ^ 2 ≤ ∑ _s : Fin 6, 4 * (bound) :=
              Finset.sum_le_sum fun s _ => hQ2frob s
          _ = 6 * (4 * (bound)) := by simp

/-- **Spectral band decomposition** (`paper/paper.tex`, with the pinching split
`Q ≼ 2 Q_HH ⊕ 2 Q_LL` in place of the `ε`-split). Six bands `(τ^{4s+4}, τ^{4s+8}]` cover the
spectrum above `τ⁴`; the heavy parts form the low-rank spike `Qtot`, and the bulk together with the
light parts forms `Ptot`. -/
theorem band_decomposition {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) {u₀ τ : ℝ} (hτ : τ = Real.exp u₀) (hlogn : Real.log n = 48 * u₀)
    (hu₀ : 2 ≤ u₀) (hτ0 : 1029 ≤ τ) (hP : u₀ ^ 2 ≤ Real.log A.permanent.re)
    (hop : ∀ j, hA.isHermitian.eigenvalues j ≤ τ ^ 28) :
    ∃ (k : ℕ) (Ptot Qtot : Matrix (Fin n) (Fin n) ℂ) (q : Fin n → Fin k → ℂ)
      (Hall : Finset (Fin n)) (TG : ℝ),
      Ptot.PosSemidef ∧ (Ptot + Qtot - A).PosSemidef ∧
      (∀ i j, Qtot i j = ∑ r, q i r * star (q j r)) ∧
      TG ≤ 12 * Real.log A.permanent.re / u₀ ∧
      (k : ℝ) * τ ^ 4 ≤ TG ∧
      ∑ i, (Qtot i i).re ≤ 2 * TG ∧
      (∀ i, i ∉ Hall → Qtot i i = 0) ∧
      (Hall.card : ℝ) ≤ 6 * (Real.log A.permanent.re / u₀) ∧
      ∑ i, max ((Ptot i i).re - 1) 0 ≤
        6 * (Real.exp (1 + Real.eulerMascheroniConstant) *
          (3 * τ / u₀ + Real.exp 1 * (1 + 48 * u₀)) * (TG / τ ^ 4)) ∧
      ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) ≤
        2 * ((1 + max 1 ((8 - 1) ^ 2)) / (47 / 2000 : ℝ) * Real.log A.permanent.re +
          2 * τ ^ 4 * (12 * Real.log A.permanent.re /
            Real.log (1 + (8 / 1029 : ℝ) * (2 - 1))) + TG / τ ^ 4) +
        2 * 6 * (6 * (4 * (τ ^ 4 * TG * (Real.exp (1 + Real.eulerMascheroniConstant) *
          (3 * τ / u₀ + Real.exp 1 * (1 + 48 * u₀)))))) := by
  classical
  set P := Real.log A.permanent.re with hPdef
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
  -- constants
  have hτ1 : 1 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hlogτ : Real.log τ = u₀ := by rw [hτ, Real.log_exp]
  have hu0pos : 0 < u₀ := by linarith
  have hP0 : 0 ≤ P := le_trans (sq_nonneg _) hP
  set Cγ := Real.exp (1 + Real.eulerMascheroniConstant) with hCγ
  set Λ := 3 * τ / u₀ + Real.exp 1 * (1 + 48 * u₀) with hΛ
  have hCγ0 : 0 ≤ Cγ := (Real.exp_pos _).le
  have hΛ0 : 0 ≤ Λ := by positivity
  have hτ4 : 8 ≤ τ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hτ0 4]
  have hτ4pos : 0 < τ ^ 4 := by positivity
  -- thresholds
  set a : ℕ → ℝ := fun s => τ ^ (4 * (s + 1)) with ha
  have ha_mono : ∀ s, a s ≤ a (s + 1) := fun s => pow_le_pow_right₀ hτ1 (by omega)
  have ha_ge : ∀ s, τ ^ 4 ≤ a s := fun s => pow_le_pow_right₀ hτ1 (by omega)
  have ha_succ : ∀ s, a (s + 1) = τ ^ 4 * a s := fun s => by
    simp only [ha, ← pow_add]
    ring_nf
  have ha_pos : ∀ s, 0 < a s := fun s => lt_of_lt_of_le hτ4pos (ha_ge s)
  have ha0 : a 0 = τ ^ 4 := by simp [ha]
  have ha6 : a 6 = τ ^ 28 := by simp [ha]
  -- the giant trace `TG`
  set TG := ∑ j, cut (τ ^ 4) (ev j) with hTG
  have hTG_le : TG ≤ 12 * P / u₀ :=
    upper_tail_trace_bound hA hdiag hτ0 hlogτ hτ4 hτ4pos hu0pos
  -- bands
  set cb : Fin 6 → Fin n → ℝ := fun s j => cut (a s) (ev j) - cut (a (s + 1)) (ev j) with hcb
  have hcbp : ∀ s j, 0 ≤ cb s j ∧ cb s j ≤ ev j ∧ cb s j ≤ a (s + 1) ∧
      (cb s j ≠ 0 → a s ≤ cb s j) := fun s j =>
    band_props (ha_pos s).le (ha_mono s) (hev0 j)
  have hsum_cb : ∀ j, ∑ s, cb s j = cut (τ ^ 4) (ev j) := fun j => by
    simp only [hcb]
    rw [Fin.sum_univ_eq_sum_range (fun s => cut (a s) (ev j) - cut (a (s + 1)) (ev j)) 6,
      Finset.sum_range_sub', ha0, ha6, cut_eq_zero (hop j), sub_zero]
  set cbulk : Fin n → ℝ := fun j => ev j - cut (τ ^ 4) (ev j) with hcbulk
  have hcbulk0 : ∀ j, 0 ≤ cbulk j := fun j => sub_nonneg.2 (cut_le_self (hev0 j))
  have hdecomp : ev = cbulk + ∑ s, cb s := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, hsum_cb, hcbulk]
    ring
  have hcbTG : ∑ s, ∑ j, cb s j ≤ TG := by
    rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => hsum_cb j)
  have hcbTG' : ∀ s, ∑ j, cb s j ≤ TG := fun s =>
    le_trans (Finset.single_le_sum (fun s' _ => Finset.sum_nonneg fun j _ => (hcbp s' j).1)
      (Finset.mem_univ s)) hcbTG
  -- the band matrices
  set Qb : Fin 6 → Matrix (Fin n) (Fin n) ℂ := fun s => specMat U (cb s) with hQb
  set Ab := specMat U cbulk with hAb
  have hAdec : A = Ab + ∑ s, Qb s := by
    rw [hAspec, hAb, hQb, ← specMat_sum, ← specMat_add, ← hdecomp]
  have hQb_psd : ∀ s, (Qb s).PosSemidef := fun s => specMat_posSemidef U fun j => (hcbp s j).1
  have hAQ : ∀ s, (A - Qb s).PosSemidef := fun s => by
    rw [hAspec]
    exact specMat_sub_posSemidef U fun j => (hcbp s j).2.1
  have hQop : ∀ s : Fin 6,
      (((a ((s : ℕ) + 1) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Qb s).PosSemidef :=
    fun s => by
      rw [← specMat_const U hU]
      exact specMat_sub_posSemidef U fun j => (hcbp s j).2.2.1
  have hfac : ∀ s : Fin 6, ∃ V : Matrix (Fin n) (Fin (Fintype.card {j // cb s j ≠ 0})) ℂ,
      Qb s = V * Vᴴ := fun s => exists_specMat_gram_of_support U (cb s) fun j => (hcbp s j).1
  have hks : ∀ s : Fin 6, (Fintype.card {j // cb s j ≠ 0} : ℝ) * a s ≤ TG := by
    intro s
    refine le_trans ?_ (hcbTG' s)
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · simpa using (hcbp s j).2.2.2 h
    · exact (hcbp s j).1
  -- heavy sets
  have hheavy : ∀ s : Fin 6, ∃ H : Finset (Fin n), (H.card : ℝ) ≤ P / u₀ ∧
      ∑ i ∈ Hᶜ, (Qb s i i).re ≤ Cγ * (Fintype.card {j // cb s j ≠ 0} : ℝ) * Λ := by
    intro s
    obtain ⟨V, hV⟩ := hfac s
    obtain ⟨H, h1, h2⟩ := exists_heavy_set hA hdiag (hAQ s) hV hu₀ hP
    refine ⟨H, h1, ?_⟩
    rw [← hτ, hlogn] at h2
    exact h2
  choose H hHc hHt using hheavy
  -- light traces
  have hTL : ∀ s : Fin 6, ∑ i ∈ (H s)ᶜ, (Qb s i i).re ≤ Cγ * Λ * (TG / τ ^ 4) := by
    intro s
    refine (hHt s).trans ?_
    have hk : (Fintype.card {j // cb s j ≠ 0} : ℝ) ≤ TG / τ ^ 4 := by
      rw [le_div_iff₀ hτ4pos]
      exact le_trans (mul_le_mul_of_nonneg_left (ha_ge s) (Nat.cast_nonneg _)) (hks s)
    calc Cγ * (Fintype.card {j // cb s j ≠ 0} : ℝ) * Λ
        = Cγ * Λ * (Fintype.card {j // cb s j ≠ 0} : ℝ) := by ring
      _ ≤ Cγ * Λ * (TG / τ ^ 4) := mul_le_mul_of_nonneg_left hk (mul_nonneg hCγ0 hΛ0)
  have hTLa : ∀ s : Fin 6, a ((s : ℕ) + 1) * ∑ i ∈ (H s)ᶜ, (Qb s i i).re ≤
      τ ^ 4 * TG * (Cγ * Λ) := by
    intro s
    have ha1 : 0 ≤ a ((s : ℕ) + 1) := (ha_pos _).le
    calc a ((s : ℕ) + 1) * ∑ i ∈ (H s)ᶜ, (Qb s i i).re
        ≤ a ((s : ℕ) + 1) * (Cγ * (Fintype.card {j // cb s j ≠ 0} : ℝ) * Λ) :=
          mul_le_mul_of_nonneg_left (hHt s) ha1
      _ = τ ^ 4 * ((Fintype.card {j // cb s j ≠ 0} : ℝ) * a s) * (Cγ * Λ) := by
          rw [ha_succ]; ring
      _ ≤ τ ^ 4 * TG * (Cγ * Λ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hks s) hτ4pos.le)
            (mul_nonneg hCγ0 hΛ0)
  -- the split matrices
  set Q1 : Fin 6 → Matrix (Fin n) (Fin n) ℂ :=
    fun s => (2 : ℂ) • blockRestrict (H s) (Qb s) with hQ1
  set Q2 : Fin 6 → Matrix (Fin n) (Fin n) ℂ :=
    fun s => (2 : ℂ) • blockRestrict (H s)ᶜ (Qb s) with hQ2
  set Qtot := ∑ s, Q1 s with hQtot
  set Ptot := Ab + ∑ s, Q2 s with hPtot
  have hQ2psd : ∀ s, (Q2 s).PosSemidef := fun s =>
    (posSemidef_blockRestrict (hQb_psd s) _).smul (by norm_num)
  have hPtot_psd : Ptot.PosSemidef :=
    (specMat_posSemidef U hcbulk0).add (Matrix.posSemidef_sum _ fun s _ => hQ2psd s)
  have hdom : (Ptot + Qtot - A).PosSemidef := by
    have h : Ptot + Qtot - A = ∑ s, (Q1 s + Q2 s - Qb s) := by
      rw [hAdec, hPtot, hQtot, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [h]
    exact Matrix.posSemidef_sum _ fun s _ => by
      have h' := posSemidef_pinch (hQb_psd s) (H s)
      rw [add_comm ((2 : ℂ) • blockRestrict (H s) (Qb s))] at h' ⊢
      exact h'
  -- the Gram factor of the spike
  obtain ⟨q, hq⟩ := exists_fin_gram_of_support (X := Fin 6 × Fin n)
    (fun i x => (if i ∈ H x.1 then ((√2 : ℝ) : ℂ) else 0) *
      (((√(cb x.1 x.2) : ℝ) : ℂ) * U i x.2))
    (fun x => cb x.1 x.2 ≠ 0)
    (fun i x hx => by
      simp only [not_not] at hx
      simp [hx])
  have hgram : ∀ i l, Qtot i l = ∑ r, q i r * star (q l r) := by
    intro i l
    rw [← hq i l, Fintype.sum_prod_type, hQtot, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hg := specMat_gram U (fun j => (hcbp s j).1) i l
    simp only [hQ1, Matrix.smul_apply, smul_eq_mul, blockRestrict_apply]
    by_cases hi : i ∈ H s
    · by_cases hl : l ∈ H s
      · simp only [hi, hl, and_self, ↓reduceIte, gram_two]
        rw [← Finset.mul_sum, ← hg]
      · simp [hi, hl]
    · simp [hi]
  have hQtot_ii : ∀ i, (Qtot i i).re = ∑ s, (if i ∈ H s then 2 * (Qb s i i).re else 0) := by
    intro i
    rw [hQtot, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hQ1, Matrix.smul_apply, smul_eq_mul, blockRestrict_apply, and_self]
    split_ifs <;> simp
  have htraceQb : ∀ s, ∑ i, (Qb s i i).re = ∑ j, cb s j := by
    intro s
    have h := congrArg Complex.re (specMat_trace U hU' (cb s))
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.ofReal_re] at h
    exact h
  -- the rank of the spike
  have hk : (Fintype.card {x : Fin 6 × Fin n // cb x.1 x.2 ≠ 0} : ℝ) * τ ^ 4 ≤ TG := by
    refine le_trans ?_ hcbTG
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · simpa using le_trans (ha_ge _) ((hcbp x.1 x.2).2.2.2 h)
    · exact (hcbp x.1 x.2).1
  refine ⟨Fintype.card {x : Fin 6 × Fin n // cb x.1 x.2 ≠ 0}, Ptot, Qtot, q,
    Finset.univ.biUnion H, TG, hPtot_psd, hdom, hgram, hTG_le, hk, ?_, ?_, ?_, ?_, ?_⟩
  · -- trace of the spike
    calc ∑ i, (Qtot i i).re = ∑ s, ∑ i, (if i ∈ H s then 2 * (Qb s i i).re else 0) := by
          simp only [hQtot_ii]; exact Finset.sum_comm
      _ ≤ ∑ s, ∑ i, 2 * (Qb s i i).re := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · linarith [posSemidef_diag_re_nonneg (hQb_psd s) i]
      _ = 2 * ∑ s, ∑ j, cb s j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, htraceQb]
      _ ≤ 2 * TG := by linarith
  · -- support of the spike
    intro i hi
    rw [hQtot, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    have his : i ∉ H s := fun h => hi (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, h⟩)
    simp [hQ1, his]
  · -- size of the heavy set
    calc ((Finset.univ.biUnion H).card : ℝ) ≤ ∑ s, ((H s).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin 6, P / u₀ := Finset.sum_le_sum fun s _ => hHc s
      _ = 6 * (P / u₀) := by simp
  · exact light_band_diagonal_excess hAdec hPtot hQ2 hdiag hQb_psd hTL
  · exact light_band_offDiag_frob hA hdiag hτ4 hU hU' hQb_psd hQop hTLa hPtot

end Bands

/-! ### The contradiction at a fixed large order -/

section Core

variable {n : ℕ}

theorem rowLen_le_sqrt_bound {N : ℕ} {C x : ℝ} (hC : 0 ≤ C) (hx : x ≤ C * √(n : ℝ))
    (hnN : n ≤ 4 * N) : x ≤ 2 * C * √(N : ℝ) := by
  have h : √(n : ℝ) ≤ 2 * √(N : ℝ) := by
    rw [show (2 : ℝ) * √(N : ℝ) = √(4 * (N : ℝ)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hnN)
  calc x ≤ C * √(n : ℝ) := hx
    _ ≤ C * (2 * √(N : ℝ)) := mul_le_mul_of_nonneg_left h hC
    _ = 2 * C * √(N : ℝ) := by ring

theorem tau_pow48 (hn : 1 ≤ n) {τ : ℝ} (hτ : τ = Real.exp (Real.log n / 48)) :
    τ ^ 48 = n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hτ, ← Real.exp_nat_mul]
  push_cast
  rw [show (48 : ℝ) * (Real.log n / 48) = Real.log n by ring, Real.exp_log hnpos]

theorem tau_sqrt {τ : ℝ} (h48 : τ ^ 48 = n) : √(n : ℝ) = τ ^ 24 := by
  rw [← h48, show τ ^ 48 = (τ ^ 24) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem tau_cube {τ : ℝ} (h48 : τ ^ 48 = n) :
    (n : ℝ) ^ ((1 : ℝ) / 3) = τ ^ 16 := by
  rw [← h48, show τ ^ 48 = (τ ^ 16) ^ 3 by ring,
    show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

theorem tau_cube_le {N : ℕ} {τ : ℝ} (h48 : τ ^ 48 = n) (hN : n ≤ 4 * N) :
    τ ^ 16 / 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hNr : (n : ℝ) ≤ 4 * N := by exact_mod_cast hN
  have h3' : (τ ^ 16 / 2) ^ 3 ≤ (N : ℝ) := by
    have : (τ ^ 16 / 2) ^ 3 = τ ^ 48 / 8 := by ring
    rw [this, h48]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have h := Real.rpow_le_rpow (by positivity) h3' (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have e : (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e] at h ⊢
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h

theorem tau_sqrt_le {N : ℕ} {τ : ℝ} (h48 : τ ^ 48 = n) (hN : n ≤ 4 * N) :
    τ ^ 24 / 2 ≤ √(N : ℝ) := by
  have hNr : (n : ℝ) ≤ 4 * N := by exact_mod_cast hN
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have : (τ ^ 24 / 2) ^ 2 = τ ^ 48 / 4 := by ring
  rw [this, h48]
  linarith

theorem F2_arith {F2 P τ TG Cγ Λ Kb c₀ : ℝ} (hP : 0 ≤ P) (hτ : 1 ≤ τ) (hKb : 0 ≤ Kb)
    (hc₀ : 0 < c₀) (hTG0 : 0 ≤ TG) (hTGP : TG ≤ 12 * P) (hCγ : 0 ≤ Cγ) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ 150 * τ)
    (hoff : F2 ≤ 2 * (Kb * P + 2 * τ ^ 4 * (12 * P / c₀) + TG / τ ^ 4) +
      2 * 6 * (6 * (4 * (τ ^ 4 * TG * (Cγ * Λ))))) :
    F2 ≤ (2 * Kb + 48 / c₀ + 24 + 518400 * Cγ) * τ ^ 5 * P := by
  have hτ5 : 1 ≤ τ ^ 5 := one_le_pow₀ hτ
  have hτ4_5 : τ ^ 4 ≤ τ ^ 5 := pow_le_pow_right₀ hτ (by norm_num)
  have t1 : Kb * P ≤ Kb * τ ^ 5 * P := by
    have := mul_le_mul_of_nonneg_left hτ5 (mul_nonneg hKb hP)
    linarith
  have t2 : 2 * τ ^ 4 * (12 * P / c₀) ≤ 24 / c₀ * τ ^ 5 * P := by
    have : 2 * τ ^ 4 * (12 * P / c₀) = 24 / c₀ * τ ^ 4 * P := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ4_5 (by positivity)) hP
  have t3 : TG / τ ^ 4 ≤ 12 * τ ^ 5 * P := by
    have h1 : TG / τ ^ 4 ≤ TG := div_le_self hTG0 (one_le_pow₀ hτ)
    have h2 : 12 * P ≤ 12 * τ ^ 5 * P := by
      have := mul_le_mul_of_nonneg_left hτ5 hP
      linarith
    linarith
  have t4 : τ ^ 4 * TG * (Cγ * Λ) ≤ 1800 * Cγ * τ ^ 5 * P := by
    have : τ ^ 4 * TG * (Cγ * Λ) ≤ τ ^ 4 * (12 * P) * (Cγ * (150 * τ)) := by
      gcongr
    have e : τ ^ 4 * (12 * P) * (Cγ * (150 * τ)) = 1800 * Cγ * τ ^ 5 * P := by ring
    linarith
  have e : (2 * Kb + 48 / c₀ + 24 + 518400 * Cγ) * τ ^ 5 * P =
      2 * (Kb * τ ^ 5 * P) + 2 * (24 / c₀ * τ ^ 5 * P) + 2 * (12 * τ ^ 5 * P) +
        288 * (1800 * Cγ * τ ^ 5 * P) := by ring
  rw [e]
  linarith

theorem k_arith {k r : ℕ} {P u₀ τ C_box TG : ℝ} (hτ : 1 ≤ τ) (hu : 1 ≤ u₀)
    (hk : (k : ℝ) * τ ^ 4 ≤ TG) (hTG : TG ≤ 12 * P / u₀) (hPup : P < 48 * u₀ * τ ^ 24)
    (hr : (r : ℝ) ≤ C_box * τ ^ 24) (h7 : 2304 * C_box ≤ τ ^ 4) (h48 : τ ^ 48 = n) :
    4 * (k * r) ≤ n := by
  have hτpos : 0 < τ := by linarith
  have hu0 : 0 < u₀ := by linarith
  have h12 : 12 * P / u₀ ≤ 576 * τ ^ 24 := by
    rw [div_le_iff₀ hu0]
    linarith
  have hk' : (k : ℝ) ≤ 576 * τ ^ 20 := by
    have h' : (k : ℝ) * τ ^ 4 ≤ 576 * τ ^ 20 * τ ^ 4 := by
      calc (k : ℝ) * τ ^ 4 ≤ 576 * τ ^ 24 := (hk.trans hTG).trans h12
        _ = 576 * τ ^ 20 * τ ^ 4 := by ring
    exact le_of_mul_le_mul_right h' (by positivity)
  have hreal : 4 * ((k : ℝ) * r) ≤ n := by
    rw [← h48]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    calc 4 * ((k : ℝ) * r) ≤ 4 * (576 * τ ^ 20 * (C_box * τ ^ 24)) := by gcongr
      _ = 2304 * C_box * τ ^ 44 := by ring
      _ ≤ τ ^ 4 * τ ^ 44 := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = τ ^ 48 := by ring
  exact_mod_cast hreal

theorem final_arith {P u₀ τ C_sp c_der C_F Cγ Λ TG F2 Sq Sqd Dp : ℝ} (hP : 0 < P)
    (hu : 0 < u₀) (hτ : 1 ≤ τ) (hCsp : 0 < C_sp) (hcd : 0 < c_der) (hCγ : 0 ≤ Cγ)
    (hTG0 : 0 ≤ TG) (h2 : 4 * (12 + 36 * C_sp) ≤ u₀) (h9 : 86400 * Cγ ≤ τ ^ 3)
    (h10 : 16 * c_der * C_F ≤ τ ^ 19) (hSq : Sq ≤ 12 * P / u₀) (hSqd : Sqd ≤ 24 * P / u₀)
    (hDp : Dp ≤ 6 * (Cγ * Λ * (TG / τ ^ 4))) (hΛ : Λ ≤ 150 * τ)
    (hTGP : TG ≤ 12 * P) (hF2 : F2 ≤ C_F * τ ^ 5 * P)
    (hlt : P < Sq + Dp + 2 * c_der / τ ^ 24 * F2 + C_sp * (Sqd + Sq)) : False := by
  have hτpos : 0 < τ := by linarith
  have hdp : Dp ≤ P / 8 := by
    have hτ3 : 0 < τ ^ 3 := by positivity
    have h1 : Cγ * Λ * (TG / τ ^ 4) ≤ Cγ * (150 * τ) * (12 * P / τ ^ 4) := by
      gcongr
    have heq : Cγ * (150 * τ) * (12 * P / τ ^ 4) = 1800 * Cγ * P / τ ^ 3 := by
      field_simp
      ring
    have h' : 1800 * Cγ * P / τ ^ 3 ≤ P / 48 := by
      rw [div_le_div_iff₀ hτ3 (by norm_num)]
      have := mul_le_mul_of_nonneg_left h9 hP.le
      linarith
    linarith
  have hF2term : 2 * c_der / τ ^ 24 * F2 ≤ P / 8 := by
    have h' : 2 * c_der / τ ^ 24 * F2 ≤ 2 * c_der / τ ^ 24 * (C_F * τ ^ 5 * P) :=
      mul_le_mul_of_nonneg_left hF2 (by positivity)
    have heq : 2 * c_der / τ ^ 24 * (C_F * τ ^ 5 * P) = 2 * c_der * C_F * P / τ ^ 19 := by
      field_simp
    have h'' : 2 * c_der * C_F * P / τ ^ 19 ≤ P / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left h10 hP.le
      linarith
    linarith
  have hu' : (12 + 36 * C_sp) * (P / u₀) ≤ P / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu (by norm_num)]
    have := mul_le_mul_of_nonneg_left h2 hP.le
    linarith
  have e1 : 12 * P / u₀ = 12 * (P / u₀) := by ring
  have e2 : 24 * P / u₀ = 24 * (P / u₀) := by ring
  rw [e1] at hSq
  rw [e2] at hSqd
  have hPu : 0 ≤ P / u₀ := by positivity
  have h3 : C_sp * (Sqd + Sq) ≤ C_sp * (36 * (P / u₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCsp.le
  have : C_sp * (36 * (P / u₀)) = 36 * C_sp * (P / u₀) := by ring
  nlinarith

/-- The spike side of the decoupling: the rescaled spike `tilde(Q)` factors through `ℂ^k` and
its trace
is `∑ (q_i + √q_i)`. -/
theorem spike_facts {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (q : Fin n → Fin k → ℂ)
    (hgram : ∀ i j, Q i j = ∑ r, q i r * star (q j r)) (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i = (√((Q i i).re))⁻¹) :
    (∀ i, 0 ≤ (Q i i).re) ∧ (∀ i, Q i i ≠ 0 → 0 < θ i) ∧
      (∀ i, decoupleWeightY Q θ i = 1 + √((Q i i).re)) ∧
      ∃ W : Matrix (Fin k) (Fin n) ℂ, decoupleQ Q θ = Wᴴ * W ∧ (decoupleQ Q θ).PosSemidef ∧
        (decoupleQ Q θ).trace.re ≤ ∑ i, (Q i i).re + ∑ i, √((Q i i).re) := by
  set Wq : Matrix (Fin n) (Fin k) ℂ := Matrix.of q with hWq
  have hQ_eq : Q = Wq * Wqᴴ := by
    ext i j
    simp [hWq, Matrix.mul_apply, Matrix.conjTranspose_apply, hgram]
  have hQpsd : Q.PosSemidef := hQ_eq ▸ Matrix.posSemidef_self_mul_conjTranspose Wq
  have hqd0 : ∀ i, 0 ≤ (Q i i).re := fun i => posSemidef_diag_re_nonneg hQpsd i
  have hQii : ∀ i, Q i i = ((Q i i).re : ℂ) := fun i =>
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hQpsd.diag_nonneg (i := i))
  have hre_ne : ∀ i, Q i i ≠ 0 → (Q i i).re ≠ 0 := fun i hi h =>
    hi (by rw [hQii, h, Complex.ofReal_zero])
  have hθpos : ∀ i, Q i i ≠ 0 → 0 < θ i := fun i hi => by
    rw [hθ]
    exact inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (hqd0 i) (Ne.symm (hre_ne i hi))))
  have hwY : ∀ i, decoupleWeightY Q θ i = 1 + √((Q i i).re) := fun i => by
    unfold decoupleWeightY
    split_ifs with h
    · simp [h]
    · simp [hθ]
  have hwQ0 : ∀ i, 0 ≤ decoupleWeightQ Q θ i := fun i => by
    unfold decoupleWeightQ
    split_ifs
    · exact le_rfl
    · have : 0 ≤ θ i := by rw [hθ]; exact inv_nonneg.2 (Real.sqrt_nonneg _)
      linarith
  refine ⟨hqd0, hθpos, hwY, Matrix.of fun r i =>
    star (((√(decoupleWeightQ Q θ i) : ℝ) : ℂ) * q i r), ?_, ?_, ?_⟩
  · ext i j
    simp only [decoupleQ, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_star, hgram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hs : star (((√(decoupleWeightQ Q θ j) : ℝ) : ℂ)) = ((√(decoupleWeightQ Q θ j) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [star_mul', hs]
    push_cast
    ring
  · unfold decoupleQ
    have : (Matrix.of fun i j => ((√(decoupleWeightQ Q θ i) * √(decoupleWeightQ Q θ j) : ℝ) : ℂ) *
        Q i j) = Matrix.diagonal (fun i => ((√(decoupleWeightQ Q θ i) : ℝ) : ℂ)) * Q *
          (Matrix.diagonal (fun i => ((√(decoupleWeightQ Q θ i) : ℝ) : ℂ)))ᴴ := by
      ext i j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose]
      ring
    rw [this]
    exact hQpsd.mul_mul_conjTranspose_same _
  · rw [← Finset.sum_add_distrib, Matrix.trace, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag, decoupleQ, Matrix.of_apply]
    rw [Complex.re_ofReal_mul, Real.mul_self_sqrt (hwQ0 i)]
    unfold decoupleWeightQ
    split_ifs with h
    · rw [zero_mul]
      linarith [hqd0 i, Real.sqrt_nonneg ((Q i i).re)]
    · have hqpos : 0 < (Q i i).re := lt_of_le_of_ne (hqd0 i) (Ne.symm (hre_ne i h))
      have hs := Real.sqrt_pos.2 hqpos
      have hss := Real.mul_self_sqrt (hqd0 i)
      rw [hθ, add_mul, one_mul]
      have : (√((Q i i).re))⁻¹ * (Q i i).re = √((Q i i).re) := by
        rw [inv_mul_eq_div, div_eq_iff hs.ne', hss]
      linarith

/-- The bulk side of the decoupling, for one principal block. -/
theorem bulk_block_le {N : ℕ} (β : Nat.Partition N) {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (θ : Fin n → ℝ)
    (hwY : ∀ i, decoupleWeightY Q θ i = 1 + √((Q i i).re)) (e : Fin N → Fin n)
    (he : Function.Injective e) {B c F2 : ℝ} (hc : 0 ≤ c) (hF20 : 0 ≤ F2)
    (hF2 : ∑ i, ∑ j, (if i = j then 0 else ‖P i j‖ ^ 2) ≤ F2) (hF2B : √F2 ≤ B)
    (hder : ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) → frobNorm E ≤ B →
        (normImmanant β (1 + E)).re ≤ Real.exp (c * frobNorm E ^ 2)) :
    (normImmanant β ((decoupleY P Q θ).submatrix e e)).re ≤
      Real.exp (∑ i, (√((Q i i).re) + max ((P i i).re - 1) 0) + c * F2) := by
  have h := normImmanant_weighted_submatrix_le β hP (decoupleWeightY Q θ)
    (fun i => √((Q i i).re) + max ((P i i).re - 1) 0)
    (fun i => by rw [hwY]; linarith [Real.sqrt_nonneg ((Q i i).re)])
    (fun i => by
      rw [hwY, Real.exp_add]
      have ha : 1 + √((Q i i).re) ≤ Real.exp (√((Q i i).re)) := by
        linarith [Real.add_one_le_exp (√((Q i i).re))]
      have hb : max (P i i).re 1 ≤ Real.exp (max ((P i i).re - 1) 0) := by
        have h1 := Real.add_one_le_exp (max ((P i i).re - 1) 0)
        have h2 : max (P i i).re 1 ≤ max ((P i i).re - 1) 0 + 1 := by
          rcases le_total (P i i).re 1 with h | h
          · rw [max_eq_right h]; linarith [le_max_right ((P i i).re - 1) 0]
          · rw [max_eq_left h]; linarith [le_max_left ((P i i).re - 1) 0]
        linarith
      exact mul_le_mul ha hb (by positivity) (Real.exp_pos _).le)
    e he hc (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hF20]; exact hF2) hF2B hder
  rwa [Real.sq_sqrt hF20] at h

theorem sum_sqrt_le_of_support (qd : Fin n → ℝ) (hqd0 : ∀ i, 0 ≤ qd i) (H : Finset (Fin n))
    (hsupp : ∀ i, i ∉ H → qd i = 0) {a b c : ℝ} (hc : 0 ≤ c) (ha : (H.card : ℝ) ≤ a)
    (hb : ∑ i, qd i ≤ b) (habc : a * b = c ^ 2) : ∑ i, √(qd i) ≤ c := by
  have hsplit : ∑ i, √(qd i) = ∑ i ∈ H, √(qd i) :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hsupp i hi]).symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := H) (f := fun i => √(qd i))
  have hsq' : ∑ i ∈ H, √(qd i) ^ 2 ≤ b := by
    calc ∑ i ∈ H, √(qd i) ^ 2 = ∑ i ∈ H, qd i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hqd0 i)
      _ ≤ ∑ i, qd i := Finset.sum_le_univ_sum_of_nonneg hqd0
      _ ≤ b := hb
  have hbound : (∑ i ∈ H, √(qd i)) ^ 2 ≤ c ^ 2 := by
    calc (∑ i ∈ H, √(qd i)) ^ 2 ≤ (H.card : ℝ) * ∑ i ∈ H, √(qd i) ^ 2 := hcs
      _ ≤ a * b := mul_le_mul ha hsq' (Finset.sum_nonneg fun i _ => by positivity)
          (le_trans (Nat.cast_nonneg _) ha)
      _ = c ^ 2 := habc
  rw [hsplit]
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) hc
    (by norm_num)).1 hbound

/-- **The contradiction at a fixed large order**: all the
asymptotic inputs are supplied as hypotheses at the order `n`, with `τ = n^{1/48}`. -/
theorem qual_core (hn : 1 ≤ n) {C_box c_eff c_der C_sp C_F : ℝ} (hC : 1 ≤ C_box)
    (hce : 0 < c_eff) (hcd : 0 < c_der) (hCsp : 0 < C_sp)
    (hCF : C_F = 2 * ((1 + max 1 ((8 - 1) ^ 2)) / (47 / 2000 : ℝ)) +
      48 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) + 24 +
      518400 * Real.exp (1 + Real.eulerMascheroniConstant))
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n)
    (hlt : A.permanent.re < (normImmanant p A).re)
    (hcap : Real.log A.permanent.re < 1 * √(n : ℝ) * Real.log n)
    (hop : ∀ j, hA.isHermitian.eigenvalues j < 3 * √(n : ℝ))
    (hderN : ∀ N : ℕ, n ≤ 4 * N → ∀ β : Nat.Partition N,
      ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ 2 * C_box * Real.sqrt N →
      ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ 2 * Real.sqrt N →
      ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) →
        frobNorm E ≤ c_eff * (N : ℝ) ^ ((1 : ℝ) / 3) →
        (normImmanant β (1 + E)).re ≤ Real.exp (c_der / Real.sqrt N * frobNorm E ^ 2))
    (hsp : ∀ (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
      ∀ (W : Matrix (Fin k) (Fin n) ℂ), Q = Wᴴ * W →
        k * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 2 →
        (normImmanant p (1 + Q)).re ≤ Real.exp (C_sp * Q.trace.re))
    {τ : ℝ} (hτdef : τ = Real.exp (Real.log n / 48))
    (h1 : 1029 ≤ τ) (h2 : 4 * (12 + 36 * C_sp) ≤ Real.log n / 48)
    (h3 : 2000 * c_der ≤ 47 * τ ^ 24) (h4 : c_der * (c_eff * τ ^ 16) ≤ 47 / 4000 * τ ^ 24)
    (h5 : 1 / 2 ≤ c_eff * τ ^ 16) (h6 : τ ^ 2 ≤ 47 / 4000 * (c_eff * τ ^ 16))
    (h7 : 2304 * C_box ≤ τ ^ 4) (h8 : 192 * C_F ≤ c_eff ^ 2 * τ ^ 2)
    (h9 : 86400 * Real.exp (1 + Real.eulerMascheroniConstant) ≤ τ ^ 3)
    (h10 : 16 * c_der * C_F ≤ τ ^ 19) : False := by
  classical
  have h48 : τ ^ 48 = n := tau_pow48 hn hτdef
  set u₀ := Real.log n / 48 with hu₀def
  set P := Real.log A.permanent.re with hPdef
  set Cγ := Real.exp (1 + Real.eulerMascheroniConstant) with hCγ
  have hτpos : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hu₀1 : 1 ≤ u₀ := by linarith
  have hu₀2 : 2 ≤ u₀ := by linarith
  have hlogτ : Real.log τ = u₀ := by rw [hτdef, Real.log_exp]
  have hu₀τ : u₀ ≤ τ := by
    have := Real.log_le_sub_one_of_pos hτpos
    linarith
  have hsqrt : √(n : ℝ) = τ ^ 24 := tau_sqrt h48
  have hlogn : Real.log n = 48 * u₀ := by rw [hu₀def]; ring
  -- the permanent
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hexpP : Real.exp P = A.permanent.re := Real.exp_log (by linarith)
  have key : ∀ X, (normImmanant p A).re ≤ Real.exp X → P < X := fun X hX => by
    rw [← Real.exp_lt_exp, hexpP]
    exact lt_of_lt_of_le hlt hX
  have hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast hh
  have hsqrt0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  -- Step 1: the Frobenius window
  have hstep1 : 47 / 4000 * (c_eff * τ ^ 16) ≤ P := by
    have hF0 : 0 ≤ frobNorm (A - 1) := Real.sqrt_nonneg _
    refine step1_real (s := τ ^ 24) hF0 (by positivity) h5 ?_ h4
      (log_permanent_ge_frobNorm hA hdiag) fun hFB => ?_
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · have h := hderN n (by omega) p (rowLen_le_sqrt_bound (by linarith) hW (by omega))
        (by linarith) (A - 1) (fun i => by simp [hdiag i])
        (by rw [tau_cube h48]; exact hFB)
      rw [add_sub_cancel, hsqrt] at h
      exact key _ h
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hstep1
  have hPu : u₀ ^ 2 ≤ P := by
    have : u₀ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by linarith) hu₀τ 2
    linarith
  have hPup : P < 48 * u₀ * τ ^ 24 := by
    rw [hsqrt, hlogn] at hcap
    linarith
  have hop' : ∀ j, hA.isHermitian.eigenvalues j ≤ τ ^ 28 := fun j => by
    have h3τ : 3 ≤ τ ^ 4 := le_trans (by linarith) (le_self_pow₀ hτ1 (by norm_num))
    have h' : 3 * τ ^ 24 ≤ τ ^ 28 := by
      calc 3 * τ ^ 24 ≤ τ ^ 4 * τ ^ 24 := mul_le_mul_of_nonneg_right h3τ (by positivity)
        _ = τ ^ 28 := by ring
    have := hop j
    rw [hsqrt] at this
    linarith
  -- Steps 2–3: the spectral bands
  obtain ⟨k, Ptot, Qtot, q, Hall, TG, hPtot, hdom, hgram, hTG, hk, htr, hsupp, hHall, hdplus,
    hoff⟩ := band_decomposition hA hdiag (u₀ := u₀) hτdef hlogn hu₀2 h1 hPu hop'
  set Λ := 3 * τ / u₀ + Real.exp 1 * (1 + 48 * u₀) with hΛ
  have hCγ0 : 0 < Cγ := Real.exp_pos _
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛle : Λ ≤ 150 * τ := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have ha : 3 * τ / u₀ ≤ 3 * τ := div_le_self (by positivity) hu₀1
    have hb : Real.exp 1 * (1 + 48 * u₀) ≤ 3 * (49 * τ) :=
      mul_le_mul he (by linarith) (by positivity) (by norm_num)
    linarith
  have hTG0 : 0 ≤ TG := le_trans (by positivity) hk
  have hTGP : TG ≤ 12 * P := hTG.trans (by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hu₀1 hP0.le
    linarith)
  -- the bulk Frobenius norm
  set F2 := ∑ i, ∑ j, (if i = j then 0 else ‖Ptot i j‖ ^ 2) with hF2
  have hF2_0 : 0 ≤ F2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs <;> positivity
  have hCF0 : 0 ≤ C_F := by rw [hCF]; positivity
  have hF2le : F2 ≤ C_F * τ ^ 5 * P := by
    rw [hCF]
    exact F2_arith hP0.le hτ1 (by positivity) (Real.log_pos (by norm_num)) hTG0 hTGP
      hCγ0.le hΛ0 hΛle hoff
  have hF2' : F2 ≤ (c_eff * (τ ^ 16 / 2)) ^ 2 := by
    have hP48 : P ≤ 48 * τ ^ 25 := by
      have : u₀ * τ ^ 24 ≤ τ * τ ^ 24 := mul_le_mul_of_nonneg_right hu₀τ (by positivity)
      have e : τ * τ ^ 24 = τ ^ 25 := by ring
      linarith
    calc F2 ≤ C_F * τ ^ 5 * P := hF2le
      _ ≤ C_F * τ ^ 5 * (48 * τ ^ 25) := mul_le_mul_of_nonneg_left hP48 (by positivity)
      _ = 192 * C_F * (τ ^ 30 / 4) := by ring
      _ ≤ c_eff ^ 2 * τ ^ 2 * (τ ^ 30 / 4) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (c_eff * (τ ^ 16 / 2)) ^ 2 := by ring
  -- Step 5: the decoupling
  set θ : Fin n → ℝ := fun i => (√((Qtot i i).re))⁻¹ with hθ
  obtain ⟨hqd0, hθpos, hwY, W, hWeq, hQtil, htrQ⟩ := spike_facts q hgram θ (fun i => rfl)
  have hkp : 4 * (k * (YoungDiagram.ofPartition p).rowLen 0) ≤ n :=
    k_arith hτ1 hu₀1 hk hTG hPup (by rwa [hsqrt] at hW) h7 h48
  set M := Real.exp (∑ i, (√((Qtot i i).re) + max ((Ptot i i).re - 1) 0) +
    2 * c_der / τ ^ 24 * F2) with hM
  have hbulkM : ∀ S : Finset (Fin n), S.card ≤ k * (YoungDiagram.ofPartition p).rowLen 0 →
      ∀ β : Nat.Partition (n - S.card),
        (YoungDiagram.ofPartition β).rowLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0 →
        (YoungDiagram.ofPartition β).colLen 0 ≤ (YoungDiagram.ofPartition p).colLen 0 →
        (normImmanant β ((decoupleY Ptot Qtot θ).submatrix (complEmb S) (complEmb S))).re ≤
          M := by
    intro S hS β hβr hβc
    have hN : n ≤ 4 * (n - S.card) := by omega
    have hsN := tau_sqrt_le h48 hN
    have hsF2 : √F2 ≤ c_eff * ((n - S.card : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      calc √F2 ≤ c_eff * (τ ^ 16 / 2) := by
            rw [Real.sqrt_le_left (by positivity)]
            exact hF2'
        _ ≤ _ := mul_le_mul_of_nonneg_left (tau_cube_le h48 hN) hce.le
    have hβrow : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤
        2 * C_box * Real.sqrt (n - S.card : ℕ) :=
      rowLen_le_sqrt_bound (by linarith) ((Nat.cast_le.2 hβr).trans hW) hN
    have hβcol : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤
        2 * Real.sqrt (n - S.card : ℕ) := by
      have hx : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ 1 * √(n : ℝ) := by
        rw [one_mul]
        exact (Nat.cast_le.2 hβc).trans hcol
      have := rowLen_le_sqrt_bound (C := 1) (by norm_num) hx hN
      linarith
    have hsNpos : 0 < √((n - S.card : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hsN
    have h := bulk_block_le β hPtot θ hwY (complEmb S) (complEmb S).injective
      (c := c_der / Real.sqrt (n - S.card : ℕ)) (by positivity) hF2_0 le_rfl hsF2
      (hderN _ hN β hβrow hβcol)
    refine h.trans (Real.exp_le_exp.2 ?_)
    have hc : c_der / Real.sqrt (n - S.card : ℕ) ≤ 2 * c_der / τ ^ 24 := by
      rw [div_le_div_iff₀ hsNpos (by positivity)]
      have := mul_le_mul_of_nonneg_left (show τ ^ 24 ≤ 2 * √((n - S.card : ℕ) : ℝ) by
        linarith) hcd.le
      linarith
    have := mul_le_mul_of_nonneg_right hc hF2_0
    linarith
  have hchain : (normImmanant p A).re ≤
      M * Real.exp (C_sp * (∑ i, (Qtot i i).re + ∑ i, √((Qtot i i).re))) := by
    refine (normImmanant_mono_of_le p hA hdom).trans ?_
    refine (normImmanant_add_le_decouple_of_shape p hPtot q hgram θ hθpos M hbulkM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (hsp k _ hQtil W hWeq (by omega)).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left htrQ hCsp.le
  rw [hM, ← Real.exp_add, Finset.sum_add_distrib] at hchain
  have hlt' := key _ hchain
  -- the final estimates
  have hPu0 : 0 ≤ P / u₀ := div_nonneg hP0.le (by linarith)
  have hSqd : ∑ i, (Qtot i i).re ≤ 24 * P / u₀ := by
    have e : 2 * (12 * P / u₀) = 24 * P / u₀ := by ring
    linarith
  have hSq : ∑ i, √((Qtot i i).re) ≤ 12 * P / u₀ :=
    sum_sqrt_le_of_support (fun i => (Qtot i i).re) hqd0 Hall
      (fun i hi => by simp [hsupp i hi]) (by rw [mul_div_assoc]; positivity) hHall hSqd
      (by ring)
  exact final_arith hP0 (by linarith) hτ1 hCsp hcd hCγ0.le hTG0 h2 h9 h10 hSq hSqd hdplus hΛle
    hTGP hF2le hlt'

end Core

end QualAssembly

open QualAssembly

/-! ### Main theorems -/

/-- **No bounded-box dominance violation at large orders**. For
every box constant `C_box ≥ 1` there is `n₀` such that for `n ≥ n₀`, every `n × n` PSD
correlation matrix `A` and every bounded-box partition `p ⊢ n` (height `h` with `h² ≤ n`, all of
the first `h` rows of length at least `h`, width at most `C_box √n`) satisfy `I_p(A) ≤ per A`. -/
theorem no_boundedBox_violation_eventually (C_box : ℝ) (hC : 1 ≤ C_box) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → (∀ i : Fin n, A i i = 1) →
      ∀ (p : Nat.Partition n),
        (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n →
        (∀ i < (YoungDiagram.ofPartition p).colLen 0,
          (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i) →
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n →
        (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨N_cap, hcap⟩ := permanent_cap_of_boundedBox hC (C_P := 1) (by norm_num)
  obtain ⟨N_op, hop⟩ := opNorm_cap_of_boundedBox hC (C_op := 3) (by norm_num)
  obtain ⟨c_eff, hce, c_der, hcd, N_der, hder⟩ :=
    derangement_bound_of_box (2 * C_box) 2 (by linarith) (by norm_num)
  obtain ⟨C_sp, hCsp, N_sp, hsp⟩ := normImmanant_one_add_spike_le C_box hC
  set Cγ := Real.exp (1 + Real.eulerMascheroniConstant) with hCγ
  set C_F := 2 * ((1 + max 1 ((8 - 1) ^ 2)) / (47 / 2000 : ℝ)) +
      48 / Real.log (1 + (8 / 1029 : ℝ) * (2 - 1)) + 24 + 518400 * Cγ with hCF
  set K : ℝ := max (max (max 1029 (Real.exp (4 * (12 + 36 * C_sp))))
    (max (2000 * c_der / 47) (4000 * c_der * c_eff / 47)))
    (max (max (1 / (2 * c_eff)) (4000 / (47 * c_eff)))
      (max (max (2304 * C_box) (192 * C_F / c_eff ^ 2)) (max (86400 * Cγ) (16 * c_der * C_F))))
    with hK
  refine ⟨max (max N_cap N_op) (max (4 * N_der) (max N_sp (⌈K ^ 48⌉₊ + 1))),
    fun n hn A hA hdiag p hh hrow hW => ?_⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hn1 : 1 ≤ n := by omega
  set τ := Real.exp (Real.log n / 48) with hτdef
  have h48 : τ ^ 48 = n := tau_pow48 hn1 hτdef
  have hK1029 : 1029 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)
  have hτK : K ≤ τ := by
    have hKn : K ^ 48 ≤ (n : ℝ) := by
      have h1 : K ^ 48 ≤ (⌈K ^ 48⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈K ^ 48⌉₊ ≤ n := by omega
      exact h1.trans (by exact_mod_cast h2)
    rw [← h48] at hKn
    exact (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos _).le (by norm_num)).1 hKn
  have hτ1 : 1 ≤ τ := by linarith
  have hKτ : ∀ x, x ≤ K → x ≤ τ := fun x hx => hx.trans hτK
  have hpow : ∀ m : ℕ, m ≠ 0 → τ ≤ τ ^ m := fun m hm => le_self_pow₀ hτ1 hm
  -- the threshold conditions
  have c1 : 1029 ≤ τ := hKτ _ hK1029
  have c2 : 4 * (12 + 36 * C_sp) ≤ Real.log n / 48 := by
    have hx : Real.exp (4 * (12 + 36 * C_sp)) ≤ τ := hKτ _ (by simp [hK])
    rw [hτdef, Real.exp_le_exp] at hx
    exact hx
  have c3 : 2000 * c_der ≤ 47 * τ ^ 24 := by
    have hx : 2000 * c_der / 47 ≤ τ := hKτ _ (by simp [hK])
    have := hpow 24 (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hx
    linarith
  have c4 : c_der * (c_eff * τ ^ 16) ≤ 47 / 4000 * τ ^ 24 := by
    have hx : 4000 * c_der * c_eff / 47 ≤ τ := hKτ _ (by simp [hK])
    rw [div_le_iff₀ (by norm_num)] at hx
    have h8' := hpow 8 (by norm_num)
    have h' : c_der * c_eff ≤ 47 / 4000 * τ ^ 8 := by linarith
    calc c_der * (c_eff * τ ^ 16) = (c_der * c_eff) * τ ^ 16 := by ring
      _ ≤ 47 / 4000 * τ ^ 8 * τ ^ 16 := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = 47 / 4000 * τ ^ 24 := by ring
  have c5 : 1 / 2 ≤ c_eff * τ ^ 16 := by
    have hx : 1 / (2 * c_eff) ≤ τ := hKτ _ (by simp [hK])
    rw [div_le_iff₀ (by positivity)] at hx
    have := mul_le_mul_of_nonneg_left (hpow 16 (by norm_num)) hce.le
    linarith
  have c6 : τ ^ 2 ≤ 47 / 4000 * (c_eff * τ ^ 16) := by
    have hx : 4000 / (47 * c_eff) ≤ τ := hKτ _ (by simp [hK])
    rw [div_le_iff₀ (by positivity)] at hx
    have h14 := mul_le_mul_of_nonneg_left (hpow 14 (by norm_num)) hce.le
    have h' : 1 ≤ 47 / 4000 * (c_eff * τ ^ 14) := by linarith
    calc τ ^ 2 = 1 * τ ^ 2 := by ring
      _ ≤ 47 / 4000 * (c_eff * τ ^ 14) * τ ^ 2 := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = 47 / 4000 * (c_eff * τ ^ 16) := by ring
  have c7 : 2304 * C_box ≤ τ ^ 4 := (hKτ _ (by simp [hK])).trans (hpow 4 (by norm_num))
  have c8 : 192 * C_F ≤ c_eff ^ 2 * τ ^ 2 := by
    have hx : 192 * C_F / c_eff ^ 2 ≤ τ := hKτ _ (by simp [hK])
    rw [div_le_iff₀ (by positivity)] at hx
    have := mul_le_mul_of_nonneg_left (hpow 2 (by norm_num)) (sq_nonneg c_eff)
    linarith
  have c9 : 86400 * Cγ ≤ τ ^ 3 := (hKτ _ (by simp [hK])).trans (hpow 3 (by norm_num))
  have c10 : 16 * c_der * C_F ≤ τ ^ 19 := (hKτ _ (by simp [hK])).trans (hpow 19 (by norm_num))
  -- the inputs at order `n`
  have hcol : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast hh
  exact qual_core hn1 hC hce hcd hCsp hCF hA hdiag p hh hW hlt
    (hcap n (by omega) A hA hdiag p hh hrow hW hlt)
    (hop n (by omega) A hA hdiag p hh hrow hW hlt)
    (fun N hN β hβr hβc E hE hF => hder N (by omega) β hβr hβc E hE hF)
    (fun k Q hQ W hQW hk => hsp n (by omega) p hW hcol k Q hQ W hQW hk)
    hτdef c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

/-- **Qualitative bounded-box reduction.** If every violation of permanental dominance by a
PSD correlation matrix
is witnessed by a bounded-box partition (box constant `C_box`), then for all large `n`, every
`n × n` PSD matrix `A` and every partition `p ⊢ n` satisfy `I_p(A) ≤ per A`, both being real. -/
theorem exists_normImmanant_le_permanent_of_boundedBox (C_box : ℝ) (hC : 1 ≤ C_box)
    (hBB : ∀ (n : ℕ), 1 ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → (∀ i : Fin n, A i i = 1) →
      (∃ q : Nat.Partition n, A.permanent.re < (normImmanant q A).re) →
      ∃ p : Nat.Partition n,
        (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n ∧
        (∀ i < (YoungDiagram.ofPartition p).colLen 0,
          (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i) ∧
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n ∧
        A.permanent.re < (normImmanant p A).re) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
      ∀ (p : Nat.Partition n),
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
        (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨n₀, hn₀⟩ := no_boundedBox_violation_eventually C_box hC
  refine ⟨max n₀ 1, fun n hn A hA p => ?_⟩
  have hperim : A.permanent.im = 0 := by
    have h := normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [normImmanant_indiscrete] at h
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p hA, hperim, ?_⟩
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [normImmanant_eq_zero_of_posSemidef_diag_eq_zero p hA hi,
      permanent_eq_zero_of_posSemidef_diag_eq_zero hA hi]
  · obtain ⟨B, c, hB, hBdiag, hc, himm, hper⟩ :=
      psd_reduction_to_corr hA fun i h => hz ⟨i, h⟩
    rw [himm p, hper, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hBB n (by omega) B hB hBdiag ⟨p, hlt⟩
    exact absurd (hn₀ n (by omega) B hB hBdiag q hq1 hq2 hq3) (not_le.2 hq4)

end Lieb
