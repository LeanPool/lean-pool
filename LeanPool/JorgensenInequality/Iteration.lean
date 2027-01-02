/-
Copyright (c) 2026 shuxuezhuyi, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: shuxuezhuyi, Michel Hua
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The iteration `Bₙ₊₁ = Bₙ A Bₙ⁻¹`

For `A` and `B` in `SL(2, ℂ)` let `B₀ = B` and `Bₙ₊₁ = Bₙ A Bₙ⁻¹`. When `A` is upper triangular the
coefficients of `Bₙ` satisfy explicit recurrences. If `|tr² A - 4| + |tr [A, B] - 2| < 1`, they
show that `Bₙ` tends to `A` when the eigenvalues of `A` are equal (`tendsto_parabolic`), and that
`A⁻ⁿ B₂ₙ Aⁿ` tends to `A` when `A` is diagonal (`tendsto_diagonal`). In a discrete group such a
sequence is eventually constant, so some `Bₙ` is equal to `A` (`exists_iterate_eq`).
-/

@[expose] public section

open Filter Topology Matrix
open scoped MatrixGroups commutatorElement

namespace LeanPool.JorgensenInequality

/-- The quantity `|tr² A - 4| + |tr [A, B] - 2|` of Jørgensen's inequality. -/
noncomputable def defect (A B : SL(2, ℂ)) : ℝ :=
  ‖(A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4‖ +
    ‖((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace - 2‖

/-- The iterates `B₀ = B`, `Bₙ₊₁ = Bₙ A Bₙ⁻¹`. -/
def iterate (A B : SL(2, ℂ)) : ℕ → SL(2, ℂ)
  | 0 => B
  | n + 1 => iterate A B n * A * (iterate A B n)⁻¹

lemma iterate_mem {K : Subgroup SL(2, ℂ)} {A B : SL(2, ℂ)} (hA : A ∈ K) (hB : B ∈ K) (n : ℕ) :
    iterate A B n ∈ K := by
  induction n with
  | zero => exact hB
  | succ n ih => exact K.mul_mem (K.mul_mem ih hA) (K.inv_mem ih)

lemma iterate_conj (P A B : SL(2, ℂ)) (n : ℕ) :
    iterate (P⁻¹ * A * P) (P⁻¹ * B * P) n = P⁻¹ * iterate A B n * P := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih]; group

lemma defect_conj (P A B : SL(2, ℂ)) : defect (P⁻¹ * A * P) (P⁻¹ * B * P) = defect A B := by
  have h (M : SL(2, ℂ)) : ((P⁻¹ * M * P : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (M : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    change ((P⁻¹ * M : SL(2, ℂ)) * (P : Matrix (Fin 2) (Fin 2) ℂ)).trace = _
    rw [trace_mul_comm]
    change ((P * (P⁻¹ * M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace = _
    rw [mul_inv_cancel_left]
  have hc : ⁅P⁻¹ * A * P, P⁻¹ * B * P⁆ = P⁻¹ * ⁅A, B⁆ * P := by
    simp only [commutatorElement_def]; group
  rw [defect, hc, h, h, defect]

/-! ### The iteration for an upper triangular `A` -/

lemma det_eq (B : SL(2, ℂ)) : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
  simpa only [det_fin_two] using B.det_coe

section Triangular

variable {A : SL(2, ℂ)} (h10 : A 1 0 = 0)

include h10

lemma diag_mul : A 0 0 * A 1 1 = 1 := by simpa [h10] using det_eq A

/-- The coefficients of `B A B⁻¹` for `A` upper triangular. -/
lemma step (B : SL(2, ℂ)) :
    (B * A * B⁻¹) 0 0 = A 0 0 + (A 0 0 - A 1 1) * (B 0 1 * B 1 0) - A 0 1 * (B 0 0 * B 1 0) ∧
    (B * A * B⁻¹) 0 1 = -(A 0 0 - A 1 1) * (B 0 0 * B 0 1) + A 0 1 * B 0 0 ^ 2 ∧
    (B * A * B⁻¹) 1 0 = (A 0 0 - A 1 1) * (B 1 0 * B 1 1) - A 0 1 * B 1 0 ^ 2 ∧
    (B * A * B⁻¹) 1 1 = A 1 1 - (A 0 0 - A 1 1) * (B 0 1 * B 1 0) + A 0 1 * (B 0 0 * B 1 0) := by
  have hd := det_eq B
  have hs (i j : Fin 2) : (B * A * B⁻¹) i j = (B.val * A.val * adjugate B.val) i j := rfl
  simp only [hs, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    cons_val_zero, cons_val_one, cons_val_fin_one, h10, mul_zero, add_zero]
  refine ⟨?_, by ring, by ring, ?_⟩
  · linear_combination A 0 0 * hd
  · linear_combination A 1 1 * hd

lemma trace_sq_sub_four : (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4 = (A 0 0 - A 1 1) ^ 2 := by
  rw [trace_fin_two]
  linear_combination 4 * diag_mul h10

lemma trace_commutator_sub_two (B : SL(2, ℂ)) :
    ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace - 2 =
      (A 0 1 * B 1 0) ^ 2 - (A 0 0 - A 1 1) ^ 2 * (B 0 1 * B 1 0) +
        (A 0 0 - A 1 1) * (A 0 1 * B 1 0) * (B 0 0 - B 1 1) := by
  have hd := det_eq B
  have ha := diag_mul h10
  have hs (i j : Fin 2) : (⁅A, B⁆ : SL(2, ℂ)) i j =
      (A.val * B.val * adjugate A.val * adjugate B.val) i j := rfl
  rw [trace_fin_two]
  simp only [hs, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    cons_val_zero, cons_val_one, cons_val_fin_one, h10, mul_zero, add_zero, zero_mul, neg_zero,
    zero_add]
  linear_combination (2 * (A 0 0 * A 1 1)) * hd + 2 * ha

end Triangular

/-! ### Scalar limits -/

/-- A complex sequence with `aₙ₊₁ = eₙ aₙ`, where `e` tends to a number of modulus `< 1`, tends
to zero. -/
lemma tendsto_zero_of_recurrence {a e : ℕ → ℂ} {z : ℂ} (he : Tendsto e atTop (𝓝 z))
    (hz : ‖z‖ < 1) (hr : ∀ n, a (n + 1) = e n * a n) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨q, hq, hq1⟩ := exists_between hz
  refine (summable_of_ratio_norm_eventually_le hq1 ?_).tendsto_atTop_zero
  filter_upwards [he.norm.eventually_le_const hq] with n hn
  rw [hr, norm_mul]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- The recurrence of the parabolic case: `cₙ` tends to zero geometrically and `aₙ` grows at most
linearly, so `aₙ cₙ` tends to zero. -/
lemma parabolic_limits {a c : ℕ → ℂ} {ε : ℂ} (hε : ‖ε‖ = 1)
    (ha : ∀ n, a (n + 1) = ε - a n * c n) (hc : ∀ n, c (n + 1) = -(c n) ^ 2) (hc0 : ‖c 0‖ < 1) :
    Tendsto c atTop (𝓝 0) ∧ Tendsto (fun n => a n * c n) atTop (𝓝 0) := by
  set r := ‖c 0‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hcle (n : ℕ) : ‖c n‖ ≤ r := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hc, norm_neg, norm_pow]; nlinarith [norm_nonneg (c n)]
  have hcpow (n : ℕ) : ‖c n‖ ≤ r ^ n := by
    induction n with
    | zero => simpa using hc0.le
    | succ n ih =>
      rw [hc, norm_neg, norm_pow, pow_succ r, pow_two]
      exact mul_le_mul ih (hcle n) (norm_nonneg _) (by positivity)
  have hale (n : ℕ) : ‖a n‖ ≤ n + ‖a 0‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ha]
      have h1 := norm_sub_le ε (a n * c n)
      rw [hε, norm_mul] at h1
      push_cast
      nlinarith [hcle n, norm_nonneg (a n), norm_nonneg (c n)]
  have hm : Tendsto (fun n : ℕ => ((n : ℝ) + ‖a 0‖) * r ^ n) atTop (𝓝 0) := by
    simpa only [add_mul, zero_add, mul_zero] using
      (tendsto_self_mul_const_pow_of_lt_one hr0 hc0).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hc0).const_mul ‖a 0‖)
  refine ⟨squeeze_zero_norm hcpow (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hc0),
    squeeze_zero_norm (fun n => ?_) hm⟩
  rw [norm_mul]
  exact mul_le_mul (hale n) (hcpow n) (norm_nonneg _) (by positivity)

/-- The recurrence of the product of the off-diagonal coefficients in the diagonal case. -/
lemma product_tendsto {p : ℕ → ℂ} {δ : ℂ} (hp : ∀ n, p (n + 1) = -(δ ^ 2) * (1 + p n) * p n)
    (hs : (1 + ‖p 0‖) * ‖δ‖ ^ 2 < 1) : Tendsto p atTop (𝓝 0) := by
  set s := (1 + ‖p 0‖) * ‖δ‖ ^ 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hstep (n : ℕ) (h : ‖p n‖ ≤ ‖p 0‖) : ‖p (n + 1)‖ ≤ s * ‖p n‖ := by
    rw [hp, norm_mul, norm_mul, norm_neg, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := norm_add_le (1 : ℂ) (p n)
    rw [norm_one] at h1
    nlinarith [sq_nonneg ‖δ‖]
  have hle (n : ℕ) : ‖p n‖ ≤ s ^ n * ‖p 0‖ ∧ ‖p n‖ ≤ ‖p 0‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep n ih.2
      refine ⟨h.trans ?_, h.trans ?_⟩
      · rw [pow_succ' s, mul_assoc s]; exact mul_le_mul_of_nonneg_left ih.1 hs0
      · nlinarith [norm_nonneg (p n), ih.2]
  exact squeeze_zero_norm (fun n => (hle n).1) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs).mul_const ‖p 0‖)

/-! ### Convergence of the iterates -/

lemma tendsto_of_entries {F : ℕ → SL(2, ℂ)} {A : SL(2, ℂ)}
    (h00 : Tendsto (fun n => F n 0 0) atTop (𝓝 (A 0 0)))
    (h01 : Tendsto (fun n => F n 0 1) atTop (𝓝 (A 0 1)))
    (h10 : Tendsto (fun n => F n 1 0) atTop (𝓝 (A 1 0)))
    (h11 : Tendsto (fun n => F n 1 1) atTop (𝓝 (A 1 1))) : Tendsto F atTop (𝓝 A) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- **The parabolic case.** If `A` is upper triangular with equal eigenvalues and the defect is
less than one, the iterates converge to `A`. -/
lemma tendsto_parabolic {A B : SL(2, ℂ)} (h10 : A 1 0 = 0) (he : A 0 0 = A 1 1) (ht : A 0 1 ≠ 0)
    (h : defect A B < 1) : Tendsto (iterate A B) atTop (𝓝 A) := by
  set F := iterate A B with hF
  have h1 : A 0 0 ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [he]; exact diag_mul h10
  have hn : ‖A 0 0‖ = 1 := by
    have := congr(‖$h1‖)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hrec (n : ℕ) := step h10 (F n)
  simp only [he, sub_self, zero_mul, neg_zero, zero_add, zero_sub, add_zero, sub_zero] at hrec
  have hc0 : ‖A 0 1 * F 0 1 0‖ < 1 := by
    rw [defect, trace_sq_sub_four h10, trace_commutator_sub_two h10, he] at h
    have h' : ‖A 0 1 * B 1 0‖ ^ 2 < 1 := by simpa using h
    change ‖A 0 1 * B 1 0‖ < 1
    nlinarith [norm_nonneg (A 0 1 * B 1 0)]
  obtain ⟨hc, hac⟩ := parabolic_limits (a := fun n => F n 0 0) (c := fun n => A 0 1 * F n 1 0)
    (he ▸ hn) (fun n => by rw [hF, iterate, (hrec n).1]; ring)
    (fun n => by rw [hF, iterate, (hrec n).2.2.1]; ring) hc0
  have ha : Tendsto (fun n => F n 0 0) atTop (𝓝 (A 0 0)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (tendsto_const_nhds (x := A 0 0)).sub hac
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [hF, iterate, (hrec n).1, he]; ring
  refine tendsto_of_entries ha ?_ ?_ ?_
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (ha.pow 2).const_mul (A 0 1)
    rw [h1, mul_one] at this
    refine this.congr fun n => ?_
    rw [hF, iterate, (hrec n).2.1]
  · have := hc.const_mul (A 0 1)⁻¹
    rw [mul_zero, ← h10] at this
    exact this.congr fun n => inv_mul_cancel_left₀ ht _
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (tendsto_const_nhds (x := A 1 1)).add hac
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [hF, iterate, (hrec n).2.2.2]; ring

/-- Conjugation by the powers of a diagonal matrix. -/
lemma conj_pow_diagonal {A : SL(2, ℂ)} (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) (B : SL(2, ℂ)) (n : ℕ) :
    ((A ^ n)⁻¹ * B * A ^ n) 0 0 = B 0 0 ∧
    ((A ^ n)⁻¹ * B * A ^ n) 0 1 = A 1 1 ^ (2 * n) * B 0 1 ∧
    ((A ^ n)⁻¹ * B * A ^ n) 1 0 = A 0 0 ^ (2 * n) * B 1 0 ∧
    ((A ^ n)⁻¹ * B * A ^ n) 1 1 = B 1 1 := by
  have hp : A 0 0 ^ n * A 1 1 ^ n = 1 := by rw [← mul_pow, diag_mul h10, one_pow]
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun i => A i i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
  have hpow : ((A ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun i => A i i ^ n := by
    change (A : Matrix (Fin 2) (Fin 2) ℂ) ^ n = _
    rw [hA, diagonal_pow]
    congr 1; funext i; simp
  have hs (i j : Fin 2) : ((A ^ n)⁻¹ * B * A ^ n) i j =
      (adjugate ((A ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) *
        ((A ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) i j := rfl
  simp only [hs, hpow, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
    Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, ite_true,
    zero_ne_one, one_ne_zero, ite_false, neg_zero, zero_mul, mul_zero, zero_add, add_zero, two_mul,
    pow_add]
  refine ⟨?_, by ring, by ring, ?_⟩
  · linear_combination B 0 0 * hp
  · linear_combination B 1 1 * hp

/-- **The diagonal case.** If `A` is diagonal and the defect is less than one, the iterates of even
index, conjugated by powers of `A`, converge to `A`. -/
lemma tendsto_diagonal {A B : SL(2, ℂ)} (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) (h : defect A B < 1) :
    Tendsto (fun n => (A ^ n)⁻¹ * iterate A B (2 * n) * A ^ n) atTop (𝓝 A) := by
  set F := iterate A B with hF
  have huv := diag_mul h10
  have hu : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv : A 1 1 = (A 0 0)⁻¹ := eq_inv_of_mul_eq_one_right huv
  have hrec (n : ℕ) := step h10 (F n)
  simp only [h01, zero_mul, sub_zero, add_zero] at hrec
  set δ := A 0 0 - A 1 1 with hδ
  have hs : (1 + ‖F 0 0 1 * F 0 1 0‖) * ‖δ‖ ^ 2 < 1 := by
    rw [defect, trace_sq_sub_four h10, trace_commutator_sub_two h10, h01, ← hδ] at h
    have e : (0 * B 1 0) ^ 2 - δ ^ 2 * (B 0 1 * B 1 0) + δ * (0 * B 1 0) * (B 0 0 - B 1 1) =
      -(δ ^ 2 * (B 0 1 * B 1 0)) := by ring
    rw [e, norm_neg, norm_mul, norm_pow] at h
    change (1 + ‖B 0 1 * B 1 0‖) * ‖δ‖ ^ 2 < 1
    linarith
  have hδ1 : ‖δ‖ < 1 := by
    nlinarith [norm_nonneg δ, mul_nonneg (norm_nonneg (F 0 0 1 * F 0 1 0)) (sq_nonneg ‖δ‖)]
  have hp : Tendsto (fun n => F n 0 1 * F n 1 0) atTop (𝓝 0) := by
    refine product_tendsto (δ := δ) (fun n => ?_) hs
    rw [hF, iterate, (hrec n).2.1, (hrec n).2.2.1]
    linear_combination -δ ^ 2 * F n 0 1 * F n 1 0 * det_eq (F n)
  have ha : Tendsto (fun n => F n 0 0) atTop (𝓝 (A 0 0)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (tendsto_const_nhds (x := A 0 0)).add (hp.const_mul δ)
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by rw [hF, iterate, (hrec n).1]
  have hd : Tendsto (fun n => F n 1 1) atTop (𝓝 (A 1 1)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (tendsto_const_nhds (x := A 1 1)).sub (hp.const_mul δ)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun n => by rw [hF, iterate, (hrec n).2.2.2]
  have hb : Tendsto (fun n => A 1 1 ^ n * F n 0 1) atTop (𝓝 0) := by
    refine tendsto_zero_of_recurrence (e := fun n => -δ * (A 1 1 * F n 0 0)) (z := -δ) ?_
      (by rwa [norm_neg]) fun n => ?_
    · simpa only [mul_comm (A 1 1), huv, mul_one] using (ha.const_mul (A 1 1)).const_mul (-δ)
    · rw [hF, iterate, (hrec n).2.1]; ring
  have hc : Tendsto (fun n => A 0 0 ^ n * F n 1 0) atTop (𝓝 0) := by
    refine tendsto_zero_of_recurrence (e := fun n => δ * (A 0 0 * F n 1 1)) (z := δ) ?_ hδ1
      fun n => ?_
    · simpa only [huv, mul_one] using (hd.const_mul (A 0 0)).const_mul δ
    · rw [hF, iterate, (hrec n).2.2.1]; ring
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id
  have hconj (n : ℕ) := conj_pow_diagonal h10 h01 (F (2 * n)) n
  refine tendsto_of_entries ?_ ?_ ?_ ?_
  · exact (ha.comp h2).congr fun n => (hconj n).1.symm
  · rw [h01]; exact (hb.comp h2).congr fun n => (hconj n).2.1.symm
  · rw [h10]; exact (hc.comp h2).congr fun n => (hconj n).2.2.1.symm
  · exact (hd.comp h2).congr fun n => (hconj n).2.2.2.symm

/-! ### Discreteness: the iterates reach `A` -/

/-- A convergent sequence of elements of a discrete subgroup is eventually equal to its limit. -/
lemma eventually_eq_of_discrete {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (K : Subgroup G) [DiscreteTopology K] {u : ℕ → G} (hK : ∀ n, u n ∈ K) {x : G}
    (hu : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, u n = x := by
  have hx : x ∈ K := K.isClosed_of_discreteTopology.mem_of_tendsto hu (.of_forall hK)
  have hu' : Tendsto (fun n => (⟨u n, hK n⟩ : K)) atTop (𝓝 ⟨x, hx⟩) :=
    tendsto_subtype_rng.2 hu
  rw [nhds_discrete, tendsto_pure] at hu'
  exact hu'.mono fun n hn => congrArg Subtype.val hn

/-- Every matrix of `SL(2, ℂ)` is conjugate in `SL(2, ℂ)` to an upper triangular one, which is
diagonal when the eigenvalues differ. -/
lemma exists_conj_triangular (A : SL(2, ℂ)) : ∃ P : SL(2, ℂ), (P⁻¹ * A * P) 1 0 = 0 ∧
    ((P⁻¹ * A * P) 0 0 = (P⁻¹ * A * P) 1 1 ∨ (P⁻¹ * A * P) 0 1 = 0) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (A 0 0 - z) * (A 1 1 - z) - A 0 1 * A 1 0 = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((A 0 0 + A 1 1) ^ 2 - 4)
    exact ⟨(A 0 0 + A 1 1 + s) / 2, by linear_combination det_eq A - hs / 4⟩
  obtain ⟨w, hw, hwz⟩ := exists_mulVec_eq_zero_iff.2
    (show det !![A 0 0 - z, A 0 1; A 1 0, A 1 1 - z] = 0 by rw [det_fin_two_of]; exact hz)
  have h0 := congrFun hwz 0
  have h1 := congrFun hwz 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one,
    cons_val_fin_one, Pi.zero_apply] at h0 h1
  -- a matrix of determinant one whose first column is the eigenvector
  obtain ⟨P, hP0, hP1⟩ : ∃ P : SL(2, ℂ), P 0 0 = w 0 ∧ P 1 0 = w 1 := by
    by_cases hx : w 0 = 0
    · have hy : w 1 ≠ 0 := fun hy => hw (by ext i; fin_cases i <;> assumption)
      exact ⟨⟨!![0, -(w 1)⁻¹; w 1, 0], by simp [det_fin_two_of, hy]⟩, hx.symm, rfl⟩
    · exact ⟨⟨!![w 0, 0; w 1, (w 0)⁻¹], by simp [det_fin_two_of, hx]⟩, rfl, rfl⟩
  have hT : (P⁻¹ * A * P) 1 0 = 0 := by
    have hs : (P⁻¹ * A * P) 1 0 = (adjugate P.val * A.val * P.val) 1 0 := rfl
    simp only [hs, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, hP0, hP1]
    linear_combination w 0 * h1 - w 1 * h0
  by_cases he : (P⁻¹ * A * P) 0 0 = (P⁻¹ * A * P) 1 1
  · exact ⟨P, hT, .inl he⟩
  set T := P⁻¹ * A * P
  have hd : T 0 0 - T 1 1 ≠ 0 := sub_ne_zero.2 he
  let Q : SL(2, ℂ) := ⟨!![1, -T 0 1 / (T 0 0 - T 1 1); 0, 1], by simp [det_fin_two_of]⟩
  have hQ : (P * Q)⁻¹ * A * (P * Q) = Q⁻¹ * T * Q := by simp only [T]; group
  have hs (i j : Fin 2) : (Q⁻¹ * T * Q) i j = (adjugate Q.val * T.val * Q.val) i j := rfl
  refine ⟨P * Q, ?_, .inr ?_⟩ <;>
    simp only [hQ, hs, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, Q, hT]
  · ring
  · field_simp; ring

/-- If the defect is less than one in a discrete group, some iterate is equal to `A`. -/
lemma exists_iterate_eq (K : Subgroup SL(2, ℂ)) [DiscreteTopology K] {A B P : SL(2, ℂ)}
    (hA : A ∈ K) (hB : B ∈ K) (h : defect A B < 1) (h10 : (P⁻¹ * A * P) 1 0 = 0)
    (hs : (P⁻¹ * A * P) 0 0 = (P⁻¹ * A * P) 1 1 ∧ (P⁻¹ * A * P) 0 1 ≠ 0 ∨
      (P⁻¹ * A * P) 0 1 = 0) : ∃ n, iterate A B n = A := by
  rw [← defect_conj P] at h
  have hP (M : SL(2, ℂ)) : P * (P⁻¹ * M * P) * P⁻¹ = M := by group
  rcases hs with ⟨he, ht⟩ | h01
  · have hl := ((tendsto_parabolic h10 he ht h).const_mul P).mul_const P⁻¹
    simp only [iterate_conj, hP] at hl
    exact (eventually_eq_of_discrete K (iterate_mem hA hB) hl).exists
  · have hl := ((tendsto_diagonal h10 h01 h).const_mul P).mul_const P⁻¹
    have e (n : ℕ) : P * (((P⁻¹ * A * P) ^ n)⁻¹ *
        iterate (P⁻¹ * A * P) (P⁻¹ * B * P) (2 * n) * (P⁻¹ * A * P) ^ n) * P⁻¹ =
        (A ^ n)⁻¹ * iterate A B (2 * n) * A ^ n := by
      have hp : (P⁻¹ * A * P) ^ n = P⁻¹ * A ^ n * P := by
        simpa using (conj_pow (a := P⁻¹) (b := A) (i := n))
      rw [hp, iterate_conj]; group
    simp only [e, hP] at hl
    obtain ⟨n, hn⟩ := (eventually_eq_of_discrete K (fun n => K.mul_mem (K.mul_mem
      (K.inv_mem (K.pow_mem hA n)) (iterate_mem hA hB _)) (K.pow_mem hA n)) hl).exists
    refine ⟨2 * n, ?_⟩
    have h1 := congr(A ^ n * $hn * (A ^ n)⁻¹)
    rw [show A ^ n * ((A ^ n)⁻¹ * iterate A B (2 * n) * A ^ n) * (A ^ n)⁻¹ =
      iterate A B (2 * n) by group] at h1
    rw [h1]; group

end LeanPool.JorgensenInequality
