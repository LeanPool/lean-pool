/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Equidistribution/Polynomial.lean
-/

public import LeanPool.ForbiddenDifferences.NumberTheory.Equidistribution.WeylCriterion
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Van der Corput Differencing and the Weyl--Lawton Polynomial Theorem

This module establishes the Kronecker--Weyl--Lawton criterion for affine sequences, van der
Corput's shifted correlation inequalities and difference theorem, and the Weyl--Lawton polynomial
equidistribution and well-distribution theorem modulo one (`n ↦ P(n)` and
`n ↦ ∑ l ∈ range (d + 1), α l * n ^ l`).

## Main declarations

- `Real.iSup_norm_stdExp_avg_nat_mul_add_le`: shift-uniform geometric-sum bound for affine
  exponential averages with irrational slope.
- `Real.tfae_nat_mul_add_modOne`, `Real.isWellDistributedModOne_nat_mul_add_iff`,
  `Real.isEquidistributedModOne_nat_mul_add_iff`: Kronecker--Weyl--Lawton affine criteria.
- `Real.exists_isWellDistributedModOne`, `Real.exists_isEquidistributedModOne`: positive
  non-vacuity witnesses via $n \mapsto n\sqrt{2}$.
- `Real.sq_norm_avg_shift_le_re_sum`, `Real.sq_norm_avg_shift_le_vanDerCorput`: van der Corput's
  shifted quantitative correlation inequalities.
- `Real.isEquidistributedModOne_of_sub_shift`, `Real.isWellDistributedModOne_of_sub_shift`: van
  der Corput's difference theorem for equidistribution and well-distribution modulo one.
- `Real.tfae_polynomial_eval_modOne`, `Real.isWellDistributedModOne_polynomial_eval_iff`,
  `Real.isEquidistributedModOne_polynomial_eval_iff`,
  `Real.exists_pos_irrational_coeff_iff_mem_Icc_natDegree`: Weyl--Lawton polynomial theorem.
- `Real.isWellDistributedModOne_sum_pow_iff`, `Real.isEquidistributedModOne_sum_pow_iff`,
  `Real.tfae_sum_pow_modOne`: explicit coefficient-sum formulations.
-/

@[expose] public section

namespace Real

private lemma tfae_three_of_iff {a b c : Prop} (ha : a ↔ c) (hb : b ↔ c) :
    List.TFAE [a, b, c] :=
  List.tfae_of_forall (b := c) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact Iff.rfl

/-! ### Kronecker--Weyl--Lawton criterion for affine sequences -/

/-- Every irrational real number has strictly positive distance to the nearest integer. -/
theorem distInt_pos_of_irrational {α : ℝ} (hα : Irrational α) : 0 < distInt α :=
  lt_of_le_of_ne (distInt_nonneg α) fun h0 ↦
    let ⟨m, hm⟩ := distInt_eq_zero_iff.mp h0.symm; hα.ne_int m hm

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]

/-- Quantitative geometric-sum bound for a shifted exponential average of $n \mapsto n\alpha +
\beta$ with irrational slope $\alpha$ and integer frequency $h \ge 1$. -/
theorem norm_stdExp_avg_nat_mul_add_le {α : ℝ} (hα : Irrational α) (β : ℝ) {h : ℕ}
    (hh : 1 ≤ h) (N m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      CircleMethod.stdExp ((h : ℝ) * (((n + m : ℕ) : ℝ) * α + β))‖ ≤
      (2 * (N : ℝ) * Real.distInt ((h : ℝ) * α))⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  set θ : ℝ := (h : ℝ) * α
  have hdist_pos : 0 < distInt θ := distInt_pos_of_irrational (hα.natCast_mul (by omega))
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
  have hne1 : CircleMethod.stdExp θ ≠ 1 := fun e ↦ by rw [e, sub_self, norm_zero] at h4; linarith
  have hgeom : ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * (((n + m : ℕ) : ℝ) * α + β)) =
      CircleMethod.stdExp ((h : ℝ) * (((m + 1 : ℕ) : ℝ) * α + β)) *
        ∑ j ∈ Finset.range N, CircleMethod.stdExp θ ^ j := by
    rw [sum_Icc_one_eq_sum_range_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]
    congr 1; dsimp only [θ]; push_cast; ring
  rw [hgeom, geom_sum_eq hne1, norm_mul, norm_inv, Complex.norm_natCast, norm_mul,
    CircleMethod.norm_stdExp, one_mul, norm_div]
  have hnum : ‖CircleMethod.stdExp θ ^ N - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow, CircleMethod.norm_stdExp])
  have hdiv : ‖CircleMethod.stdExp θ ^ N - 1‖ / ‖CircleMethod.stdExp θ - 1‖ ≤ (2 * distInt θ)⁻¹ :=
    (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq (by field_simp; ring)
  exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)

/-- Quantitative shift-uniform geometric-sum bound for exponential averages of $n \mapsto n\alpha +
\beta$ with irrational slope $\alpha$ and integer frequency $h \ge 1$. -/
theorem iSup_norm_stdExp_avg_nat_mul_add_le {α : ℝ} (hα : Irrational α) (β : ℝ) {h : ℕ}
    (hh : 1 ≤ h) (N : ℕ) :
    (⨆ m : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      CircleMethod.stdExp ((h : ℝ) * (((n + m : ℕ) : ℝ) * α + β))‖) ≤
      (2 * (N : ℝ) * Real.distInt ((h : ℝ) * α))⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  exact ciSup_le fun m ↦ norm_stdExp_avg_nat_mul_add_le hα β hh N m

private lemma not_isEquidistributedModOne_nat_mul_add_of_not_irrational {α : ℝ}
    (hα : ¬ Irrational α) (β : ℝ) :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + β) := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hα
  refine not_isEquidistributedModOne_of_periodic_fract q.pos fun n ↦ ?_
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def]; field_simp
  rw [show (((n + q.den : ℕ) : ℝ) * (q : ℝ) + β) = ((n : ℝ) * (q : ℝ) + β) + (q.num : ℝ) by
    push_cast; linear_combination hmul, Int.fract_add_intCast]

/-- Kronecker--Weyl--Lawton criterion for affine sequences: $n \mapsto n\alpha + \beta$ is
well-distributed modulo $1$ if and only if $\alpha$ is irrational. -/
theorem isWellDistributedModOne_nat_mul_add_iff (α β : ℝ) :
    IsWellDistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + β) ↔ Irrational α := by
  refine ⟨fun hs ↦ by_contra fun hα ↦
    not_isEquidistributedModOne_nat_mul_add_of_not_irrational hα β hs.isEquidistributedModOne,
    fun hα ↦ isWellDistributedModOne_of_tendsto_iSup_stdExp fun h hh ↦ ?_⟩
  set C : ℝ := (2 * distInt ((h : ℝ) * α))⁻¹
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ C * (1 / (N : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun N ↦ iSup_norm_stdExp_avg_nonneg (fun n : ℕ ↦ (n : ℝ) * α + β) h N)
    fun N ↦ (iSup_norm_stdExp_avg_nat_mul_add_le hα β hh N).trans_eq (by dsimp only [C]; ring)

/-- Kronecker--Weyl criterion for equidistribution of affine sequences: $n \mapsto n\alpha + \beta$
is equidistributed modulo $1$ if and only if $\alpha$ is irrational. -/
theorem isEquidistributedModOne_nat_mul_add_iff (α β : ℝ) :
    IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + β) ↔ Irrational α :=
  ⟨fun hs ↦ by_contra fun hα ↦ not_isEquidistributedModOne_nat_mul_add_of_not_irrational hα β hs,
    fun hα ↦ ((isWellDistributedModOne_nat_mul_add_iff α β).mpr hα).isEquidistributedModOne⟩

/-- Three-way Kronecker--Weyl--Lawton equivalence for affine sequences $n \mapsto n\alpha + \beta$
modulo $1$. -/
theorem tfae_nat_mul_add_modOne (α β : ℝ) :
    List.TFAE [IsWellDistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + β),
      IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + β), Irrational α] :=
  tfae_three_of_iff (isWellDistributedModOne_nat_mul_add_iff α β)
    (isEquidistributedModOne_nat_mul_add_iff α β)

/-- Homogeneous Kronecker--Weyl--Lawton criterion: $n \mapsto n\alpha$ is well-distributed
modulo $1$ if and only if $\alpha$ is irrational. -/
theorem isWellDistributedModOne_nat_mul_iff (α : ℝ) :
    IsWellDistributedModOne (fun n : ℕ ↦ (n : ℝ) * α) ↔ Irrational α := by
  simpa only [add_zero] using isWellDistributedModOne_nat_mul_add_iff α 0

/-- Homogeneous Kronecker--Weyl criterion: $n \mapsto n\alpha$ is equidistributed modulo $1$ if and
only if $\alpha$ is irrational. -/
theorem isEquidistributedModOne_nat_mul_iff (α : ℝ) :
    IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α) ↔ Irrational α := by
  simpa only [add_zero] using isEquidistributedModOne_nat_mul_add_iff α 0

/-- Non-vacuity witness: $n \mapsto n\sqrt{2}$ is well-distributed modulo $1$. -/
theorem exists_isWellDistributedModOne : ∃ s : ℕ → ℝ, IsWellDistributedModOne s :=
  ⟨fun n : ℕ ↦ (n : ℝ) * √2, (isWellDistributedModOne_nat_mul_iff √2).mpr irrational_sqrt_two⟩

/-- Non-vacuity witness: $n \mapsto n\sqrt{2}$ is equidistributed modulo $1$. -/
theorem exists_isEquidistributedModOne : ∃ s : ℕ → ℝ, IsEquidistributedModOne s :=
  ⟨fun n : ℕ ↦ (n : ℝ) * √2, (isEquidistributedModOne_nat_mul_iff √2).mpr irrational_sqrt_two⟩

/-! ### Van der Corput's shifted correlation inequalities and difference theorem -/

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
      ∑ x ∈ s, ((s.card : ℝ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, f y ^ 2) :=
    Finset.sum_congr rfl fun x _ ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h0
  linarith

private lemma norm_sq_eq_mul_star_re (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma sum_Icc_symm_eq_diag_add_two_offDiag (H : ℕ) {g : ℕ → ℕ → ℝ}
    (hsym : ∀ r t, g t r = g r t) :
    (∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc 1 H, g r t) = (∑ r ∈ Finset.Icc 1 H, g r r) +
      2 * ∑ d ∈ Finset.Icc 1 (H - 1), ∑ t ∈ Finset.Icc 1 (H - d), g (t + d) t := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hsplit : (∑ r ∈ Finset.Icc 1 (H + 1), ∑ t ∈ Finset.Icc 1 (H + 1), g r t) =
        (∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc 1 H, g r t) +
          g (H + 1) (H + 1) + 2 * ∑ t ∈ Finset.Icc 1 H, g (H + 1) t := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 H)]
      simp_rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 H)]
      rw [Finset.sum_add_distrib, show (∑ x ∈ Finset.Icc 1 H, g x (H + 1)) =
        ∑ x ∈ Finset.Icc 1 H, g (H + 1) x from Finset.sum_congr rfl fun x _ ↦ hsym (H + 1) x]; ring
    rw [hsplit, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 H)]
    rcases Nat.eq_zero_or_pos H with rfl | hH; · simp
    have hrow : (∑ d ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc 1 (H + 1 - d), g (t + d) t) =
        (∑ d ∈ Finset.Icc 1 (H - 1), ∑ t ∈ Finset.Icc 1 (H - d), g (t + d) t) +
          ∑ t ∈ Finset.Icc 1 H, g (H + 1) t := by
      have hH1 : H = H - 1 + 1 := by omega
      conv_lhs => rw [hH1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (H - 1))]
      simp only [← hH1, show H + 1 - H = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
      have hinner : ∀ d ∈ Finset.Icc 1 (H - 1), (∑ t ∈ Finset.Icc 1 (H + 1 - d), g (t + d) t) =
          (∑ t ∈ Finset.Icc 1 (H - d), g (t + d) t) + g (H + 1) (H + 1 - d) := fun d hd ↦ by
        rw [Finset.mem_Icc] at hd; rw [show H + 1 - d = (H - d) + 1 by omega,
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 (H - d)), show H - d + 1 + d = H + 1 by omega]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, add_assoc]
      congr 1; rw [Nat.add_comm 1 H]
      have hbij : (∑ d ∈ Finset.Icc 1 (H - 1), g (H + 1) (H + 1 - d)) =
          ∑ t ∈ Finset.Icc 2 H, g (H + 1) t := by
        refine Finset.sum_bij (fun d _ ↦ H + 1 - d) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_Icc] at hd₁ hd₂; omega
        · intro t ht; rw [Finset.mem_Icc] at ht
          exact ⟨H + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hsplit1 : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hbij, add_comm, hsplit1, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]; linarith

private lemma sum_two_mul_sub_mul_le_cube_div_three (H : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (d : ℝ)) * (d : ℝ) ≤ (H : ℝ) ^ 3 / 3 := by
  suffices h : ∀ m : ℕ, (2 * ∑ d ∈ Finset.Icc 1 m, (d : ℝ) = (m : ℝ) * ((m : ℝ) + 1)) ∧
      (6 * ∑ d ∈ Finset.Icc 1 m, (((m : ℝ) + 1) - (d : ℝ)) * (d : ℝ) =
        (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) by
    rcases Nat.eq_zero_or_pos H with rfl | hH; · simp
    have hm := (h (H - 1)).2
    have hcast : ((H - 1 : ℕ) : ℝ) + 1 = (H : ℝ) := by exact_mod_cast Nat.sub_add_cancel hH
    rw [hcast, show ((H - 1 : ℕ) : ℝ) + 2 = (H : ℝ) + 1 by linarith,
      show ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 by linarith] at hm
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨by rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; push_cast; linarith, ?_⟩
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), show
      (∑ d ∈ Finset.Icc 1 m, (((m + 1 : ℕ) : ℝ) + 1 - (d : ℝ)) * (d : ℝ)) =
        (∑ d ∈ Finset.Icc 1 m, (((m : ℝ) + 1 - (d : ℝ)) * (d : ℝ))) +
          ∑ d ∈ Finset.Icc 1 m, (d : ℝ) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring]
    push_cast; linarith

private def vdcSupport (N H : ℕ) : Finset ℤ := Finset.Icc (1 - (H : ℤ)) ((N : ℤ) - 1)

private def vdcWindow (z : ℕ → ℂ) (N m : ℕ) (j : ℤ) : ℂ :=
  if 1 ≤ j ∧ j ≤ (N : ℤ) then z (j.toNat + m) else 0

private lemma card_vdcSupport {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) :
    ((vdcSupport N H).card : ℝ) = (N : ℝ) + (H : ℝ) - 1 := by
  dsimp only [vdcSupport]; rw [Int.card_Icc]
  have hcast : (((((N : ℤ) - 1 + 1 - (1 - (H : ℤ))).toNat : ℕ) : ℤ)) = (N : ℤ) + (H : ℤ) - 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  exact_mod_cast hcast

private lemma sum_vdcWindow_mul (z w : ℕ → ℂ) (N H m d t : ℕ) (ht : 1 ≤ t) (htd : t + d ≤ H) :
    (∑ k ∈ vdcSupport N H,
      vdcWindow z N m (k + ((t + d : ℕ) : ℤ)) * star (vdcWindow w N m (k + (t : ℤ)))) =
      ∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (w (j + m)) := by
  have hsub : (Finset.Icc 1 (N - d)).image (fun j : ℕ ↦ (j : ℤ) - (t : ℤ)) ⊆ vdcSupport N H := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj; dsimp only [vdcSupport]; rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective (sub_left_inj.mp hab))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (N : ℤ) := ⟨by omega, by omega⟩
    have hjd : (j : ℤ) - (t : ℤ) + ((t + d : ℕ) : ℤ) = ((j + d : ℕ) : ℤ) := by omega
    have hjd1 : (1 : ℤ) ≤ ((j + d : ℕ) : ℤ) ∧ ((j + d : ℕ) : ℤ) ≤ (N : ℤ) := ⟨by omega, by omega⟩
    simp only [vdcWindow, sub_add_cancel, hj1, hjd, hjd1, and_self, ↓reduceIte, Int.toNat_natCast]
    rw [show j + d + m = j + m + d by omega]
  · intro k _ hnot
    by_cases hkt : (1 : ℤ) ≤ k + (t : ℤ) ∧ k + (t : ℤ) ≤ (N : ℤ)
    · have hktd : ¬ ((1 : ℤ) ≤ k + ((t + d : ℕ) : ℤ) ∧ k + ((t + d : ℕ) : ℤ) ≤ (N : ℤ)) :=
        fun ⟨_, _⟩ ↦ hnot (Finset.mem_image.mpr
          ⟨(k + (t : ℤ)).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      simp only [vdcWindow, hktd, ↓reduceIte, zero_mul]
    · simp only [vdcWindow, hkt, ↓reduceIte, star_zero, mul_zero]

private lemma sum_vdcWindow_shift (z : ℕ → ℂ) (N H m : ℕ) {r : ℕ} (hr : r ∈ Finset.Icc 1 H) :
    ∑ k ∈ vdcSupport N H, vdcWindow z N m (k + (r : ℤ)) = ∑ n ∈ Finset.Icc 1 N, z (n + m) := by
  rw [Finset.mem_Icc] at hr
  have h := sum_vdcWindow_mul z (fun _ ↦ 1) N H m 0 r hr.1 (by omega)
  have hmul (j : ℤ) : vdcWindow z N m j * star (vdcWindow (fun _ ↦ 1) N m j) = vdcWindow z N m j :=
    by dsimp only [vdcWindow]; split_ifs <;> simp
  simpa only [Nat.add_zero, Nat.sub_zero, hmul, star_one, mul_one] using h

private lemma sum_min_sub_one_re_eq (z : ℕ → ℂ) (N H m : ℕ) :
    (∑ d ∈ Finset.Icc 1 (min (H - 1) (N - 1)),
      ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re) =
    ∑ d ∈ Finset.Icc 1 (H - 1),
      ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun d hd hnot ↦ ?_
  rw [Finset.mem_Icc] at hd hnot; simp [show N - d = 0 by omega]

/-- Quantitative shifted van der Corput correlation inequality on positive indices ($n \ge 1$). -/
theorem sq_norm_avg_shift_le_re_sum_of_one_le {z : ℕ → ℂ} (hz : ∀ n, 1 ≤ n → ‖z n‖ ≤ 1)
    {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m)‖ ^ 2 ≤
      ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
        ((H : ℝ) * (N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (min (H - 1) (N - 1)),
          ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re) :=
  by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, z (n + m)
  set R : ℝ := (H : ℝ) * (N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (min (H - 1) (N - 1)),
    ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re
  have hsum_eq : (H : ℂ) * S =
      ∑ k ∈ vdcSupport N H, ∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun r hr ↦ sum_vdcWindow_shift z N H m hr]; simp [S]
  have hcs : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + (H : ℝ) - 1) *
      ∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2 := by
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2
      _ = ‖∑ k ∈ vdcSupport N H, ∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2 := by
        rw [← hsum_eq, norm_mul, Complex.norm_natCast]; ring
      _ ≤ (∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((vdcSupport N H).card : ℝ) *
            ∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq _ _
      _ = ((N : ℝ) + (H : ℝ) - 1) *
            ∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2 := by
        rw [card_vdcSupport hN hH]
  let g : ℕ → ℕ → ℝ := fun r t ↦
    (∑ k ∈ vdcSupport N H, vdcWindow z N m (k + (r : ℤ)) * star (vdcWindow z N m (k + (t : ℤ)))).re
  have hsym (r t : ℕ) : g t r = g r t := by
    dsimp only [g]
    have hstar : (∑ k ∈ vdcSupport N H,
          vdcWindow z N m (k + (t : ℤ)) * star (vdcWindow z N m (k + (r : ℤ)))) =
        star (∑ k ∈ vdcSupport N H,
          vdcWindow z N m (k + (r : ℤ)) * star (vdcWindow z N m (k + (t : ℤ)))) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star, mul_comm]
    rw [hstar, Complex.star_def, Complex.conj_re]
  have hquad : (∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2) =
      ∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc 1 H, g r t := by
    have hk : ∀ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2 =
        ∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Finset.Icc 1 H,
          (vdcWindow z N m (k + (r : ℤ)) * star (vdcWindow z N m (k + (t : ℤ)))).re := fun _ _ ↦ by
      rw [norm_sq_eq_mul_star_re, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_congr rfl hk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Complex.re_sum _ _).symm
  have hdiag : (∑ r ∈ Finset.Icc 1 H, g r r) ≤ (H : ℝ) * (N : ℝ) := by
    have hr : ∀ r ∈ Finset.Icc 1 H, g r r ≤ (N : ℝ) := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr; dsimp only [g]
      have hc := sum_vdcWindow_mul z z N H m 0 r hr.1 (by omega)
      simp only [Nat.add_zero, Nat.sub_zero] at hc; rw [hc, Complex.re_sum]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ by
        rw [← norm_sq_eq_mul_star_re]; have := (Finset.mem_Icc.mp hj).1
        nlinarith [hz (j + m) (by omega), norm_nonneg (z (j + m))]).trans_eq (by simp)
    exact (Finset.sum_le_sum hr).trans_eq (by simp)
  have hoff : (∑ d ∈ Finset.Icc 1 (H - 1), ∑ t ∈ Finset.Icc 1 (H - d), g (t + d) t) =
      ∑ d ∈ Finset.Icc 1 (min (H - 1) (N - 1)), ((H - d : ℕ) : ℝ) *
        (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re := by
    rw [sum_min_sub_one_re_eq]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have ht_eq : ∀ t ∈ Finset.Icc 1 (H - d),
        g (t + d) t = (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re :=
      fun t ht ↦ by
        rw [Finset.mem_Icc] at ht; dsimp only [g]
        rw [sum_vdcWindow_mul z z N H m d t ht.1 (by omega)]
    rw [Finset.sum_congr rfl ht_eq, Finset.sum_const, Nat.card_Icc,
      show H - d + 1 - 1 = H - d by omega, nsmul_eq_mul]
  have hquad_le :
      (∑ k ∈ vdcSupport N H, ‖∑ r ∈ Finset.Icc 1 H, vdcWindow z N m (k + (r : ℤ))‖ ^ 2) ≤ R := by
    rw [hquad, sum_Icc_symm_eq_diag_add_two_offDiag H hsym, hoff]; dsimp only [R]; linarith
  have hprod : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + (H : ℝ) - 1) * R :=
    hcs.trans (mul_le_mul_of_nonneg_left hquad_le (by linarith))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((N : ℝ)⁻¹ * ‖S‖) ^ 2
    _ = ((H : ℝ) ^ 2 * ‖S‖ ^ 2) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2) := by field_simp
    _ ≤ (((N : ℝ) + (H : ℝ) - 1) * R) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) * R := by ring

/-- Quantitative shifted van der Corput correlation inequality for unit-disk sequences. -/
theorem sq_norm_avg_shift_le_re_sum {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m)‖ ^ 2 ≤
      ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
        ((H : ℝ) * (N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (min (H - 1) (N - 1)),
          ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re) :=
  sq_norm_avg_shift_le_re_sum_of_one_le (fun n _ ↦ hz n) hN hH m

/-- Normalized exponential-average van der Corput inequality on positive indices ($n \ge 1$). -/
theorem sq_norm_avg_shift_le_vanDerCorput_of_one_le {z : ℕ → ℂ} (hz : ∀ n, 1 ≤ n → ‖z n‖ ≤ 1)
    {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m)‖ ^ 2 ≤ ((N + H : ℝ) / (N : ℝ)) *
      (1 / (H : ℝ) + (H : ℝ) / (3 * (N : ℝ)) + (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
        (1 - (d : ℝ) / (H : ℝ)) *
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m + d) * star (z (n + m))‖) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hfirst := sq_norm_avg_shift_le_re_sum_of_one_le hz hN hH m
  rw [sum_min_sub_one_re_eq] at hfirst
  have hterm : ∀ d ∈ Finset.Icc 1 (H - 1),
      ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re ≤
        ((H : ℝ) - (d : ℝ)) * (d : ℝ) + ((H : ℝ) - (d : ℝ)) * (N : ℝ) *
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m + d) * star (z (n + m))‖ := by
    intro d hd; rw [Finset.mem_Icc] at hd
    have hHd : ((H - d : ℕ) : ℝ) = (H : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
    have hHd_nn : 0 ≤ (H : ℝ) - (d : ℝ) := by rw [← hHd]; exact Nat.cast_nonneg _
    let f : ℕ → ℂ := fun n ↦ z (n + m + d) * star (z (n + m))
    have hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1 := fun n hn ↦ by
      have := (Finset.mem_Icc.mp hn).1; dsimp only [f]; rw [norm_mul, norm_star]
      nlinarith [hz (n + m + d) (by omega), hz (n + m) (by omega),
        norm_nonneg (z (n + m + d)), norm_nonneg (z (n + m))]
    have hsub : Finset.Icc 1 (N - d) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.sub_le N d)
    have hsdiff : (∑ j ∈ Finset.Icc 1 (N - d), f j) =
        (∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - d), f n := by
      rw [eq_sub_iff_add_eq, add_comm, Finset.sum_sdiff hsub]
    have hcard_le : ((Finset.Icc 1 N \ Finset.Icc 1 (N - d)).card : ℝ) ≤ (d : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
      exact_mod_cast (by omega : (N + 1 - 1) - (N - d + 1 - 1) ≤ d)
    have hrem : ‖∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - d), f n‖ ≤ (d : ℝ) :=
      (norm_sum_le _ _).trans (((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun n hn ↦
        hf n (Finset.mem_sdiff.mp hn).1).trans_eq (by simp)).trans hcard_le)
    have hre : (∑ j ∈ Finset.Icc 1 (N - d), f j).re ≤
        (d : ℝ) + (N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n‖ := by
      have hn_eq : (N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n‖ =
          ‖∑ n ∈ Finset.Icc 1 N, f n‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_inv_cancel_left₀ hNpos.ne']
      have hsub_le : ‖∑ j ∈ Finset.Icc 1 (N - d), f j‖ ≤
          ‖∑ n ∈ Finset.Icc 1 N, f n‖ + ‖∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - d), f n‖ := by
        rw [hsdiff]; exact norm_sub_le _ _
      linarith [Complex.re_le_norm (∑ j ∈ Finset.Icc 1 (N - d), f j), hrem]
    rw [hHd]; exact (mul_le_mul_of_nonneg_left hre hHd_nn).trans_eq (by ring)
  set A : ℕ → ℝ := fun d ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m + d) * star (z (n + m))‖
  set B' : ℝ := (H : ℝ) * (N : ℝ) + (H : ℝ) ^ 3 / 3 +
    2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (d : ℝ)) * A d
  have hB_le : (H : ℝ) * (N : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (H - 1),
      ((H - d : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 1 (N - d), z (j + m + d) * star (z (j + m))).re ≤ B' :=
    by
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, show (∑ x ∈ Finset.Icc 1 (H - 1),
        ((H : ℝ) - (x : ℝ)) * (N : ℝ) * A x) =
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (d : ℝ)) * A d by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum_le
    dsimp only [B']; linarith [sum_two_mul_sub_mul_le_cube_div_three H]
  have hB'_nn : 0 ≤ B' := add_nonneg (by positivity) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun d hd ↦ mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (by have := (Finset.mem_Icc.mp hd).2; omega)))
      (norm_nonneg _)))
  have hpref_nn : 0 ≤ (N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hpref_le : (N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2) ≤
      (N + H : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hfirst.trans ((mul_le_mul_of_nonneg_left hB_le hpref_nn).trans ?_)
  refine (mul_le_mul_of_nonneg_right hpref_le hB'_nn).trans_eq ?_
  have hsum_div : (∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * A d) =
      (H : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (d : ℝ)) * A d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  rw [hsum_div]; dsimp only [B']; field_simp

/-- Quantitative shifted van der Corput inequality in normalized exponential-average form. -/
theorem sq_norm_avg_shift_le_vanDerCorput {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m)‖ ^ 2 ≤ ((N + H : ℝ) / (N : ℝ)) *
      (1 / (H : ℝ) + (H : ℝ) / (3 * (N : ℝ)) + (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1),
        (1 - (d : ℝ) / (H : ℝ)) *
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + m + d) * star (z (n + m))‖) :=
  sq_norm_avg_shift_le_vanDerCorput_of_one_le (fun n _ ↦ hz n) hN hH m

private lemma tendsto_iSup_stdExp_of_sub_shift {ι : Type*} [Nonempty ι] {s : ℕ → ℝ} {σ : ι → ℕ}
    (h : ℝ) (hdiff : ∀ d : ℕ, 1 ≤ d → Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp (h * (s (n + σ i + d) - s (n + σ i)))‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + σ i))‖)
      Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; linarith [hH_gt, show 0 < 4 / ε ^ 2 by positivity]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have h1H_lt : 1 / (H : ℝ) < ε ^ 2 / 4 := by
    rw [div_lt_iff₀ hHpos]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hH_gt]
  set E : ℕ → ℕ → ℝ := fun d N ↦ ⨆ i : ι,
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * (s (n + σ i + d) - s (n + σ i)))‖
  set U : ℕ → ℝ := fun N ↦ ((N + H : ℝ) / (N : ℝ)) * (1 / (H : ℝ) + (H : ℝ) / (3 * (N : ℝ)) +
    (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * E d N)
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (1 / (H : ℝ))) := by
    have hratio : Filter.Tendsto (fun N : ℕ ↦ (N + H : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
      refine Filter.Tendsto.congr' (f₁ := fun N : ℕ ↦ (1 : ℝ) + (H : ℝ) * (1 / (N : ℝ))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
      · simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (H : ℝ))
    have hmid : Filter.Tendsto (fun N : ℕ ↦ (H : ℝ) / (3 * (N : ℝ))) Filter.atTop (nhds 0) := by
      rw [show (fun N : ℕ ↦ (H : ℝ) / (3 * (N : ℝ))) =
          fun N : ℕ ↦ ((H : ℝ) / 3) * (1 / (N : ℝ)) by ext N; ring]
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((H : ℝ) / 3)
    have hsum : Filter.Tendsto
        (fun N : ℕ ↦ ∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * E d N)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 (H - 1), (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun d hd ↦ by
        simpa only [mul_zero] using
          (hdiff d (Finset.mem_Icc.mp hd).1).const_mul (1 - (d : ℝ) / (H : ℝ))
    have hinner := (tendsto_const_nhds (x := 1 / (H : ℝ)).add hmid).add
      (hsum.const_mul (2 / (H : ℝ)))
    simp only [mul_zero, add_zero] at hinner; simpa only [one_mul] using hratio.mul hinner
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hU_lim (ε ^ 2 / 4 - 1 / (H : ℝ)) (sub_pos.mpr h1H_lt)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hUN : U N < ε ^ 2 / 4 := by
    have hdist := hN₀ N (le_of_max_le_left hN); rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hbdd : BddAbove (Set.range fun i : ι ↦
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + σ i))‖) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact norm_stdExp_avg_le_one s h N (σ i)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_ciSup hbdd i₀))]
  have hle : (⨆ i : ι,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + σ i))‖) ≤ ε / 2 := by
    refine ciSup_le fun i ↦ ?_
    let z : ℕ → ℂ := fun n ↦ CircleMethod.stdExp (h * s n)
    have hvdc := sq_norm_avg_shift_le_vanDerCorput (fun n ↦ (CircleMethod.norm_stdExp _).le)
      hN1 hH1 (σ i) (z := z)
    have hcorr_le (d : ℕ) :
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + σ i + d) * star (z (n + σ i))‖ ≤ E d N := by
      have hbdd_d : BddAbove (Set.range fun j : ι ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp (h * (s (n + σ j + d) - s (n + σ j)))‖) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; simpa only [Nat.add_right_comm] using
          norm_stdExp_avg_le_one (fun n ↦ s (n + d) - s n) h N (σ j)⟩
      have hterm_eq : (∑ n ∈ Finset.Icc 1 N, z (n + σ i + d) * star (z (n + σ i))) =
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * (s (n + σ i + d) - s (n + σ i))) :=
        Finset.sum_congr rfl fun n _ ↦ by
          dsimp only [z]; rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring
      rw [hterm_eq]; exact le_ciSup hbdd_d i
    have hsq_le : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + σ i)‖ ^ 2 ≤ U N := by
      refine hvdc.trans ?_; dsimp only [U]; gcongr with d hd
      · rw [Finset.mem_Icc] at hd
        exact sub_nonneg.mpr ((div_le_one hHpos).mpr (Nat.cast_le.mpr (by omega)))
      · exact hcorr_le d
    have hnn : 0 ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + σ i)‖ := norm_nonneg _
    nlinarith [show ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, z (n + σ i)‖ ^ 2 ≤ (ε / 2) ^ 2 by linarith]
  linarith

/-- Van der Corput's difference theorem for equidistribution modulo $1$: if $n \mapsto s(n + d) -
s(n)$ is equidistributed modulo $1$ for every $d \ge 1$, then $s$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_of_sub_shift {s : ℕ → ℝ}
    (hdiff : ∀ d : ℕ, 1 ≤ d → IsEquidistributedModOne (fun n ↦ s (n + d) - s n)) :
    IsEquidistributedModOne s :=
  isEquidistributedModOne_of_tendsto_stdExp fun h hh ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := tendsto_iSup_stdExp_of_sub_shift (ι := Unit) (σ := fun _ ↦ 0) (h : ℝ) fun d hd ↦ by
      simpa only [Nat.add_zero, ciSup_const, ← tendsto_zero_iff_norm_tendsto_zero] using
        (hdiff d hd).tendsto_stdExp hh
    simpa only [Nat.add_zero, ciSup_const] using h0

/-- Van der Corput's difference theorem for well-distribution modulo $1$: if $n \mapsto s(n + d) -
s(n)$ is well-distributed modulo $1$ for all $d \ge 1$, then $s$ is well-distributed modulo $1$. -/
theorem isWellDistributedModOne_of_sub_shift {s : ℕ → ℝ}
    (hdiff : ∀ d : ℕ, 1 ≤ d → IsWellDistributedModOne (fun n ↦ s (n + d) - s n)) :
    IsWellDistributedModOne s :=
  isWellDistributedModOne_of_tendsto_iSup_stdExp fun h hh ↦
    tendsto_iSup_stdExp_of_sub_shift (ι := ℕ) (σ := id) (h : ℝ) fun d hd ↦ by
      simpa only [id_eq, Nat.add_right_comm] using (hdiff d hd).tendsto_iSup_stdExp hh

/-! ### Weyl--Lawton polynomial equidistribution and well-distribution theorem -/

/-- For any $P \in \mathbb{R}[X]$, having a positive-degree irrational coefficient is equivalent to
having an irrational coefficient at an index $l \in \{1, \dots, \deg P\}$. -/
theorem exists_pos_irrational_coeff_iff_mem_Icc_natDegree (P : Polynomial ℝ) :
    (∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)) ↔
      ∃ l ∈ Finset.Icc 1 P.natDegree, Irrational (P.coeff l) :=
  ⟨fun ⟨l, hl1, hIrr⟩ ↦ ⟨l, Finset.mem_Icc.mpr
    ⟨hl1, Polynomial.le_natDegree_of_ne_zero hIrr.ne_zero⟩, hIrr⟩,
   fun ⟨l, hl, hIrr⟩ ↦ ⟨l, (Finset.mem_Icc.mp hl).1, hIrr⟩⟩

private lemma coeff_sum_range_C_mul_X_pow (K : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (K + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff m =
      if m ≤ K then f m else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (K + 1)) m]
  by_cases hm : m ≤ K
  · have hmem : m ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    simp only [hmem, hm, ↓reduceIte]
  · have hmem : m ∉ Finset.range (K + 1) := by simp; omega
    simp only [hmem, hm, ↓reduceIte]

private lemma polynomial_eq_sum_range_of_natDegree_le {Q : Polynomial ℝ} {K : ℕ}
    (hQ : Q.natDegree ≤ K) :
    Q = ∑ j ∈ Finset.range (K + 1), Polynomial.C (Q.coeff j) * Polynomial.X ^ j := by
  ext m; rw [coeff_sum_range_C_mul_X_pow]
  split_ifs with hm; · rfl
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma polynomial_eq_sum_range_add_sum_Icc {P : Polynomial ℝ} {K : ℕ}
    (hK : K ≤ P.natDegree) :
    P = (∑ j ∈ Finset.range (K + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j) +
      ∑ j ∈ Finset.Icc (K + 1) P.natDegree, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
  conv_lhs => rw [polynomial_eq_sum_range_of_natDegree_le (le_rfl : P.natDegree ≤ P.natDegree)]
  have hunion : Finset.range (P.natDegree + 1) =
      Finset.range (K + 1) ∪ Finset.Icc (K + 1) P.natDegree := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) P.natDegree) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma eval_sum_C_mul_X_pow (S : Finset ℕ) (f : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ S, Polynomial.C (f j) * Polynomial.X ^ j).eval x = ∑ j ∈ S, f j * x ^ j := by
  rw [← Polynomial.coe_evalRingHom, map_sum]; simp

private lemma coeff_linear_pow (a b : ℝ) (j m : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ j).coeff m =
      if m ≤ j then a ^ m * b ^ (j - m) * (j.choose m : ℝ) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ s ∈ Finset.range (j + 1),
      ((Polynomial.C a * Polynomial.X) ^ s * Polynomial.C b ^ (j - s) *
          (j.choose s : Polynomial ℝ)).coeff m =
        if m = s then a ^ s * b ^ (j - s) * (j.choose s : ℝ) else 0 := fun s _ ↦ by
    rw [show (Polynomial.C a * Polynomial.X) ^ s * Polynomial.C b ^ (j - s) *
        (j.choose s : Polynomial ℝ) =
      Polynomial.C (a ^ s * b ^ (j - s) * (j.choose s : ℝ)) * Polynomial.X ^ s by
      rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast]; simp only [map_mul]; ring,
      Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range (j + 1)) m]
  by_cases hm : m ≤ j
  · have hmem : m ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    simp only [hmem, hm, ↓reduceIte]
  · have hmem : m ∉ Finset.range (j + 1) := by simp; omega
    simp only [hmem, hm, ↓reduceIte]

private lemma coeff_sum_range_comp_linear (K : ℕ) (f : ℕ → ℝ) (a b : ℝ) (m : ℕ) :
    ((∑ j ∈ Finset.range (K + 1), Polynomial.C (f j) * Polynomial.X ^ j).comp
      (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff m =
      ∑ j ∈ Finset.range (K + 1),
        f j * (if m ≤ j then a ^ m * b ^ (j - m) * (j.choose m : ℝ) else 0) := by
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, coeff_linear_pow]

private lemma coeff_sum_range_comp_linear_eq_zero_of_lt {K m : ℕ} (hKm : K < m) (f : ℕ → ℝ)
    (a b : ℝ) :
    ((∑ j ∈ Finset.range (K + 1), Polynomial.C (f j) * Polynomial.X ^ j).comp
      (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff m = 0 := by
  rw [coeff_sum_range_comp_linear]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hnot : ¬ (m ≤ j) := by rw [Finset.mem_range] at hj; omega
  simp only [hnot, ↓reduceIte, mul_zero]

private lemma coeff_sum_range_comp_linear_self (K : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    ((∑ j ∈ Finset.range (K + 1), Polynomial.C (f j) * Polynomial.X ^ j).comp
      (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff K = f K * a ^ K := by
  rw [coeff_sum_range_comp_linear, Finset.sum_range_succ]
  have hzero : ∀ j ∈ Finset.range K,
      f j * (if K ≤ j then a ^ K * b ^ (j - K) * (j.choose K : ℝ) else 0) = 0 := fun j hj ↦ by
    have hnot : ¬ (K ≤ j) := by rw [Finset.mem_range] at hj; omega
    simp only [hnot, ↓reduceIte, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]; simp

private lemma exists_int_pow_add_mul_sub_pow (M k r j : ℕ) :
    ∃ z : ℤ, (((M * k + r : ℕ) : ℝ) ^ j - (r : ℝ) ^ j) = (M : ℝ) * (z : ℝ) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨((M * k + r : ℕ) : ℤ) * z + (k : ℤ) * (r : ℤ) ^ j, ?_⟩
    rw [show (((M * k + r : ℕ) : ℝ) ^ (j + 1) - (r : ℝ) ^ (j + 1)) =
      ((M * k + r : ℕ) : ℝ) * (((M * k + r : ℕ) : ℝ) ^ j - (r : ℝ) ^ j) +
        (M : ℝ) * ((k : ℝ) * (r : ℝ) ^ j) by push_cast; ring, hz]
    push_cast; ring

private lemma exists_pos_nat_mul_eq_int_of_forall_not_irrational (S : Finset ℕ) (f : ℕ → ℝ)
    (hrat : ∀ j ∈ S, ¬ Irrational (f j)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ j ∈ S, ∃ p : ℤ, (M : ℝ) * f j = (p : ℝ) := by
  classical
  let q : ℕ → ℚ := fun j ↦
    if hj : j ∈ S then (exists_rat_of_not_irrational (hrat j hj)).choose else 0
  have hq : ∀ j (hj : j ∈ S), f j = (q j : ℝ) := fun j hj ↦ by
    simp only [q, hj, ↓reduceDIte]; exact (exists_rat_of_not_irrational (hrat j hj)).choose_spec
  refine ⟨∏ j ∈ S, (q j).den, Finset.one_le_prod fun j _ ↦ (q j).pos, fun j hj ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) hj
  have hden : ((q j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).pos.ne'
  exact ⟨(q j).num * (c : ℤ), by rw [hc, hq j hj, Rat.cast_def]; push_cast; field_simp⟩

private lemma exists_int_eval_sum_arithProg_sub (S : Finset ℕ) (f : ℕ → ℝ) (M k r : ℕ)
    (hM : ∀ j ∈ S, ∃ p : ℤ, (M : ℝ) * f j = (p : ℝ)) :
    ∃ z : ℤ, (∑ j ∈ S, Polynomial.C (f j) * Polynomial.X ^ j).eval (((M * k + r : ℕ) : ℝ)) -
      (∑ j ∈ S, Polynomial.C (f j) * Polynomial.X ^ j).eval (r : ℝ) = (z : ℝ) := by
  classical
  have hterm : ∀ j ∈ S, ∃ z : ℤ, f j * (((M * k + r : ℕ) : ℝ) ^ j - (r : ℝ) ^ j) = (z : ℝ) :=
    fun j hj ↦ by
      obtain ⟨p, hp⟩ := hM j hj; obtain ⟨m, hm⟩ := exists_int_pow_add_mul_sub_pow M k r j
      exact ⟨p * m, by rw [hm, ← mul_assoc, mul_comm (f j) (M : ℝ), hp]; push_cast; ring⟩
  choose z hz using hterm
  refine ⟨∑ j ∈ S, if hj : j ∈ S then z j hj else 0, ?_⟩
  rw [eval_sum_C_mul_X_pow, eval_sum_C_mul_X_pow, ← Finset.sum_sub_distrib, Int.cast_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by simp only [hj, ↓reduceDIte]; rw [← mul_sub, hz j hj]

private lemma isWellDistributedModOne_of_natDegree_le_of_irrational :
    ∀ (k : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ k + 1 → Irrational (Q.coeff (k + 1)) →
      IsWellDistributedModOne (fun n : ℕ ↦ Q.eval (n : ℝ))
  | 0, Q, hdeg, hIrr => by
    have hQ := polynomial_eq_sum_range_of_natDegree_le hdeg
    have heval : (fun n : ℕ ↦ Q.eval (n : ℝ)) = fun n : ℕ ↦ (n : ℝ) * Q.coeff 1 + Q.coeff 0 := by
      ext n; conv_lhs => rw [hQ]
      rw [eval_sum_C_mul_X_pow]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one]; ring
    rw [heval]; exact (isWellDistributedModOne_nat_mul_add_iff (Q.coeff 1) (Q.coeff 0)).mpr hIrr
  | k + 1, Q, hdeg, hIrr => by
    refine isWellDistributedModOne_of_sub_shift fun u hu ↦ ?_
    set lin : Polynomial ℝ := Polynomial.C 1 * Polynomial.X + Polynomial.C (u : ℝ)
    set ΔQ : Polynomial ℝ := Q.comp lin - Q
    have hQl : Q.comp lin =
        (∑ j ∈ Finset.range (k + 3), Polynomial.C (Q.coeff j) * Polynomial.X ^ j).comp lin := by
      rw [← polynomial_eq_sum_range_of_natDegree_le hdeg]
    have hΔ_deg : ΔQ.natDegree ≤ k + 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      dsimp only [ΔQ]; rw [Polynomial.coeff_sub, hQl]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · rw [coeff_sum_range_comp_linear_self (k + 2) (fun j ↦ Q.coeff j)]; simp
      · rw [coeff_sum_range_comp_linear_eq_zero_of_lt hgt (fun j ↦ Q.coeff j),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    have hΔ_irr : Irrational (ΔQ.coeff (k + 1)) := by
      dsimp only [ΔQ]
      rw [Polynomial.coeff_sub, hQl, coeff_sum_range_comp_linear (k + 2) (fun j ↦ Q.coeff j),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∀ j ∈ Finset.range (k + 1),
          Q.coeff j * (if k + 1 ≤ j then 1 ^ (k + 1) * (u : ℝ) ^ (j - (k + 1)) *
            (j.choose (k + 1) : ℝ) else 0) = 0 := fun j hj ↦ by
        have hnot : ¬ (k + 1 ≤ j) := by rw [Finset.mem_range] at hj; omega
        simp only [hnot, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero hzero, zero_add]
      simp only [le_rfl, show k + 1 ≤ k + 2 by omega, ↓reduceIte, Nat.sub_self, Nat.choose_self,
        show k + 2 - (k + 1) = 1 by omega, Nat.choose_succ_self_right (k + 1)]
      rw [show Q.coeff (k + 1) * (1 ^ (k + 1) * (u : ℝ) ^ 0 * ((1 : ℕ) : ℝ)) +
          Q.coeff (k + 2) * (1 ^ (k + 1) * (u : ℝ) ^ 1 * ((k + 1 + 1 : ℕ) : ℝ)) -
          Q.coeff (k + 1) = (((k + 2) * u : ℕ) : ℝ) * Q.coeff (k + 2) by push_cast; ring]
      exact hIrr.natCast_mul (by positivity)
    have ih := isWellDistributedModOne_of_natDegree_le_of_irrational k ΔQ hΔ_deg hΔ_irr
    have heval : (fun n : ℕ ↦ Q.eval (((n + u : ℕ) : ℝ)) - Q.eval (n : ℝ)) =
        fun n : ℕ ↦ ΔQ.eval (n : ℝ) := by
      ext n; dsimp only [ΔQ, lin]; simp [Polynomial.eval_comp, Nat.cast_add]
    rwa [heval]

private lemma not_isEquidistributedModOne_polynomial_of_forall_not_irrational {P : Polynomial ℝ}
    (hrat : ∀ l : ℕ, 1 ≤ l → ¬ Irrational (P.coeff l)) :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ P.eval (n : ℝ)) := by
  obtain ⟨Q, hQ1, hQ_int⟩ := exists_pos_nat_mul_eq_int_of_forall_not_irrational
    (Finset.Icc 1 P.natDegree) (fun j ↦ P.coeff j) fun j hj ↦ hrat j (Finset.mem_Icc.mp hj).1
  refine not_isEquidistributedModOne_of_periodic_fract hQ1 fun n ↦ ?_
  have hP_split : P = Polynomial.C (P.coeff 0) +
      ∑ j ∈ Finset.Icc 1 P.natDegree, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one, zero_add] using
      polynomial_eq_sum_range_add_sum_Icc (Nat.zero_le P.natDegree)
  obtain ⟨Z, hZ⟩ := exists_int_eval_sum_arithProg_sub (Finset.Icc 1 P.natDegree)
    (fun j ↦ P.coeff j) Q 1 n hQ_int
  have hstep : P.eval (((n + Q : ℕ) : ℝ)) = P.eval (n : ℝ) + (Z : ℝ) := by
    have heq : n + Q = Q * 1 + n := by omega
    have h1 : P.eval (((n + Q : ℕ) : ℝ)) = P.coeff 0 +
        (∑ j ∈ Finset.Icc 1 P.natDegree, Polynomial.C (P.coeff j) * Polynomial.X ^ j).eval
          (((Q * 1 + n : ℕ) : ℝ)) := by
      conv_lhs => rw [hP_split, heq]; rw [Polynomial.eval_add, Polynomial.eval_C]
    have h2 : P.eval (n : ℝ) = P.coeff 0 +
        (∑ j ∈ Finset.Icc 1 P.natDegree, Polynomial.C (P.coeff j) * Polynomial.X ^ j).eval
          (n : ℝ) := by
      conv_lhs => rw [hP_split]; rw [Polynomial.eval_add, Polynomial.eval_C]
    linarith [hZ]
  rw [hstep, Int.fract_add_intCast]

/-- Weyl--Lawton polynomial well-distribution theorem: for $P \in \mathbb{R}[X]$, the sequence
$n \mapsto P(n)$ is well-distributed modulo $1$ if and only if $P$ has an irrational coefficient
of degree $l \ge 1$. -/
theorem isWellDistributedModOne_polynomial_eval_iff (P : Polynomial ℝ) :
    IsWellDistributedModOne (fun n : ℕ ↦ P.eval (n : ℝ)) ↔
      ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l) := by
  refine ⟨fun hs ↦ by_contra fun hnot ↦ ?_, fun hex ↦ ?_⟩
  · push Not at hnot
    exact not_isEquidistributedModOne_polynomial_of_forall_not_irrational hnot
      hs.isEquidistributedModOne
  · classical
    rw [exists_pos_irrational_coeff_iff_mem_Icc_natDegree] at hex
    let S : Finset ℕ := (Finset.Icc 1 P.natDegree).filter fun l ↦ Irrational (P.coeff l)
    have hS : S.Nonempty := by
      rcases hex with ⟨l, hl, hIrr⟩; exact ⟨l, Finset.mem_filter.mpr ⟨hl, hIrr⟩⟩
    set L : ℕ := S.max' hS
    have hL_mem : L ∈ S := Finset.max'_mem S hS
    have hL_Icc : L ∈ Finset.Icc 1 P.natDegree := (Finset.mem_filter.mp hL_mem).1
    have hL_irr : Irrational (P.coeff L) := (Finset.mem_filter.mp hL_mem).2
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL_Icc).1
    have hrat_tail : ∀ j ∈ Finset.Icc (L + 1) P.natDegree, ¬ Irrational (P.coeff j) :=
      fun j hj hIrr ↦ by
        rw [Finset.mem_Icc] at hj
        have := Finset.le_max' S j (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, hIrr⟩); omega
    set P₀ : Polynomial ℝ := ∑ j ∈ Finset.range (L + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j
    set R : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc (L + 1) P.natDegree, Polynomial.C (P.coeff j) * Polynomial.X ^ j
    have hP_split : P = P₀ + R := polynomial_eq_sum_range_add_sum_Icc (Finset.mem_Icc.mp hL_Icc).2
    obtain ⟨M, hM1, hM_int⟩ := exists_pos_nat_mul_eq_int_of_forall_not_irrational
      (Finset.Icc (L + 1) P.natDegree) (fun j ↦ P.coeff j) hrat_tail
    refine isWellDistributedModOne_of_arithProg hM1 fun r _ ↦ ?_
    set lin : Polynomial ℝ := Polynomial.C (M : ℝ) * Polynomial.X + Polynomial.C (r : ℝ)
    set Qr : Polynomial ℝ := P₀.comp lin + Polynomial.C (R.eval (r : ℝ))
    have hQr_deg : Qr.natDegree ≤ (L - 1) + 1 := by
      rw [Nat.sub_add_cancel hL1, Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      dsimp only [Qr, P₀]
      rw [Polynomial.coeff_add, coeff_sum_range_comp_linear_eq_zero_of_lt hm, Polynomial.coeff_C]
      simp [show m ≠ 0 by omega]
    have hQr_irr : Irrational (Qr.coeff ((L - 1) + 1)) := by
      rw [Nat.sub_add_cancel hL1]; dsimp only [Qr, P₀]
      rw [Polynomial.coeff_add, coeff_sum_range_comp_linear_self L (fun j ↦ P.coeff j),
        Polynomial.coeff_C]
      simp only [show L ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [show P.coeff L * (M : ℝ) ^ L = (((M ^ L : ℕ) : ℝ)) * P.coeff L by push_cast; ring]
      exact hL_irr.natCast_mul (pow_ne_zero L (by omega))
    have hQr_wd := isWellDistributedModOne_of_natDegree_le_of_irrational (L - 1) Qr hQr_deg hQr_irr
    choose z hz using fun k ↦ exists_int_eval_sum_arithProg_sub (Finset.Icc (L + 1) P.natDegree)
      (fun j ↦ P.coeff j) M k r hM_int
    have hseq_eq : (fun k : ℕ ↦ P.eval (((M * k + r : ℕ) : ℝ))) =
        fun k : ℕ ↦ Qr.eval (k : ℝ) + (z k : ℝ) := by
      ext k
      have hPeval : P.eval (((M * k + r : ℕ) : ℝ)) =
          P₀.eval (((M * k + r : ℕ) : ℝ)) + R.eval (((M * k + r : ℕ) : ℝ)) := by
        rw [hP_split, Polynomial.eval_add]
      have hQreval : Qr.eval (k : ℝ) = P₀.eval (((M * k + r : ℕ) : ℝ)) + R.eval (r : ℝ) := by
        dsimp only [Qr, lin]; simp [Polynomial.eval_comp, Nat.cast_add, Nat.cast_mul]
      linarith [hz k]
    rw [hseq_eq]
    exact (isWellDistributedModOne_add_int_iff (fun k : ℕ ↦ Qr.eval (k : ℝ)) z).mpr hQr_wd

/-- Weyl's polynomial equidistribution theorem: for $P \in \mathbb{R}[X]$, the sequence
$n \mapsto P(n)$ is equidistributed modulo $1$ if and only if $P$ has an irrational coefficient
of degree $l \ge 1$. -/
theorem isEquidistributedModOne_polynomial_eval_iff (P : Polynomial ℝ) :
    IsEquidistributedModOne (fun n : ℕ ↦ P.eval (n : ℝ)) ↔
      ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l) :=
  ⟨fun hs ↦ by_contra fun hnot ↦ by
    push Not at hnot
    exact not_isEquidistributedModOne_polynomial_of_forall_not_irrational hnot hs,
   fun hex ↦ ((isWellDistributedModOne_polynomial_eval_iff P).mpr hex).isEquidistributedModOne⟩

/-- Three-way Weyl--Lawton equivalence for polynomial sequences $n \mapsto P(n)$ modulo $1$. -/
theorem tfae_polynomial_eval_modOne (P : Polynomial ℝ) :
    List.TFAE [IsWellDistributedModOne (fun n : ℕ ↦ P.eval (n : ℝ)),
      IsEquidistributedModOne (fun n : ℕ ↦ P.eval (n : ℝ)),
      ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)] :=
  tfae_three_of_iff (isWellDistributedModOne_polynomial_eval_iff P)
    (isEquidistributedModOne_polynomial_eval_iff P)

private lemma exists_irrational_coeff_sum_range_iff (d : ℕ) (α : ℕ → ℝ) :
    (∃ l : ℕ, 1 ≤ l ∧
      Irrational ((∑ j ∈ Finset.range (d + 1), Polynomial.C (α j) * Polynomial.X ^ j).coeff l)) ↔
      ∃ l ∈ Finset.Icc 1 d, Irrational (α l) := by
  simp_rw [coeff_sum_range_C_mul_X_pow d α]
  refine ⟨fun ⟨l, hl1, hIrr⟩ ↦ ?_, fun ⟨l, hl, hIrr⟩ ↦ ?_⟩
  · by_cases hld : l ≤ d
    · simp only [hld, ↓reduceIte] at hIrr; exact ⟨l, Finset.mem_Icc.mpr ⟨hl1, hld⟩, hIrr⟩
    · simp only [hld, ↓reduceIte] at hIrr; exact (not_irrational_zero hIrr).elim
  · rw [Finset.mem_Icc] at hl; exact ⟨l, hl.1, by simp only [hl.2, ↓reduceIte]; exact hIrr⟩

/-- Explicit coefficient-sum Weyl--Lawton criterion: $n \mapsto \sum_{l=0}^d \alpha_l n^l$ is
well-distributed modulo $1$ if and only if some $\alpha_l$ with $1 \le l \le d$ is irrational. -/
theorem isWellDistributedModOne_sum_pow_iff (d : ℕ) (α : ℕ → ℝ) :
    IsWellDistributedModOne (fun n : ℕ ↦ ∑ l ∈ Finset.range (d + 1), α l * (n : ℝ) ^ l) ↔
      ∃ l ∈ Finset.Icc 1 d, Irrational (α l) := by
  simp_rw [← eval_sum_C_mul_X_pow (Finset.range (d + 1)) α]
  rw [isWellDistributedModOne_polynomial_eval_iff, exists_irrational_coeff_sum_range_iff]

/-- Explicit coefficient-sum Weyl equidistribution criterion: $n \mapsto \sum_{l=0}^d \alpha_l n^l$
is equidistributed modulo $1$ if and only if some $\alpha_l$ with $1 \le l \le d$ is irrational. -/
theorem isEquidistributedModOne_sum_pow_iff (d : ℕ) (α : ℕ → ℝ) :
    IsEquidistributedModOne (fun n : ℕ ↦ ∑ l ∈ Finset.range (d + 1), α l * (n : ℝ) ^ l) ↔
      ∃ l ∈ Finset.Icc 1 d, Irrational (α l) := by
  simp_rw [← eval_sum_C_mul_X_pow (Finset.range (d + 1)) α]
  rw [isEquidistributedModOne_polynomial_eval_iff, exists_irrational_coeff_sum_range_iff]

/-- Three-way Weyl--Lawton equivalence for explicit polynomial sums
$n \mapsto \sum_{l=0}^d \alpha_l n^l$ modulo $1$. -/
theorem tfae_sum_pow_modOne (d : ℕ) (α : ℕ → ℝ) :
    List.TFAE [IsWellDistributedModOne (fun n : ℕ ↦ ∑ l ∈ Finset.range (d + 1), α l * (n : ℝ) ^ l),
      IsEquidistributedModOne (fun n : ℕ ↦ ∑ l ∈ Finset.range (d + 1), α l * (n : ℝ) ^ l),
      ∃ l ∈ Finset.Icc 1 d, Irrational (α l)] :=
  tfae_three_of_iff (isWellDistributedModOne_sum_pow_iff d α)
    (isEquidistributedModOne_sum_pow_iff d α)

end Real
