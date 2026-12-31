/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.CellBounds
public import LeanPool.SetsOfUniqueness.Pseudofunction

/-!
# The two consequences on `F`, and the large cells (PROOF.md, 5.3 to 5.5)

Where the partial sums are at most `M`, the terms of the series in the cells `j` and `-j` add up to
at most `2 M` (5.3). With the bounds of 5.2 it follows that the size of a cell at `y₀` times
`|sin (2π j (y - y₀) / d)|` is at most `C M` at the points `y` of `F` (5.4). Only finitely many
cells are large, because the coefficients tend to `0` (5.5).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The terms with the frequencies `P < |n| ≤ P + k` add up to a difference of two partial sums. -/
theorem ps_diff (c : ℤ → ℂ) (y : 𝕋) (P k : ℕ) :
    ∑ i ∈ Finset.range k, (c ((P + 1 + i : ℕ) : ℤ) * AddCircle.fourier ((P + 1 + i : ℕ) : ℤ) y +
      c (-((P + 1 + i : ℕ) : ℤ)) * AddCircle.fourier (-((P + 1 + i : ℕ) : ℤ)) y) =
      partialSum c (P + k) y - partialSum c P y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show P + (k + 1) = P + k + 1 by ring, partialSum_succ,
      show P + 1 + k = P + k + 1 by ring]
    ring

/-- A sum over the `k` integers `p, …, p + k - 1`, written as a sum over `0 ≤ i < k`. -/
theorem sum_Icc_eq_range (g : ℤ → ℂ) (p : ℤ) (k : ℕ) :
    ∑ n ∈ Finset.Icc p (p + k - 1), g n = ∑ i ∈ Finset.range k, g (p + i) := by
  refine (Finset.sum_nbij' (fun i : ℕ => p + i) (fun n : ℤ => (n - p).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro i _; simp
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro i _; rfl

/-- (5.3) for `j ≥ 1`: where the partial sums are at most `M`, the terms of the series in the cells
`j` and `-j` add up to at most `2 M`. -/
theorem near_odd (c : ℤ → ℂ) (y : 𝕋) (M d : ℝ) (hd : 0 < d) (h : ∀ N : ℕ, ‖partialSum c N y‖ ≤ M)
    (j : ℤ) (hj : 1 ≤ j) (p q p' q' : ℤ) (h1 : ∀ n, cell d n = j ↔ p ≤ n ∧ n ≤ q)
    (h2 : ∀ n, cell d n = -j ↔ p' ≤ n ∧ n ≤ q') :
    ‖∑ n ∈ Finset.Icc p q, c n * AddCircle.fourier n y +
      ∑ n ∈ Finset.Icc p' q', c n * AddCircle.fourier n y‖ ≤
      2 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  have e1 : ∑ n ∈ Finset.Icc p' q', c n * AddCircle.fourier n y =
      ∑ n ∈ Finset.Icc p q, c (-n) * AddCircle.fourier (-n) y := by
    refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      rw [← h1, cell_neg, (h2 n).mpr hn, neg_neg]
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      rw [← h2, cell_neg, (h1 n).mpr hn]
    · intro n _; simp
    · intro n _; simp
    · intro n _; simp
  rw [e1, ← Finset.sum_add_distrib]
  by_cases hpq : p ≤ q
  swap
  · rw [Finset.Icc_eq_empty hpq, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) hM
  have hp : 1 ≤ p := by
    by_contra hp
    have h3 := (h1 p).mpr ⟨le_rfl, hpq⟩
    have h4 := cell_mono hd (show p ≤ 0 by omega)
    have h5 : cell d 0 = 0 := by simp [cell]
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℕ, p = P + 1 := ⟨(p - 1).toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q = p + k - 1 := ⟨(q - p + 1).toNat, by omega⟩
  rw [hk, sum_Icc_eq_range
    (fun n => c n * AddCircle.fourier n y + c (-n) * AddCircle.fourier (-n) y)]
  have := ps_diff c y P k
  have e2 : ∑ i ∈ Finset.range k, (c (p + i) * AddCircle.fourier (p + i) y +
      c (-(p + i)) * AddCircle.fourier (-(p + i)) y) =
        partialSum c (P + k) y - partialSum c P y := by
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP]; push_cast; rfl
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  linarith [h (P + k), h P]

/-- (5.3) for `j = 0`: where the partial sums are at most `M`, so is the sum of the terms in the
cell `0`, which is itself a partial sum. -/
theorem centre (c : ℤ → ℂ) (y : 𝕋) (M d : ℝ) (h : ∀ N : ℕ, ‖partialSum c N y‖ ≤ M)
    (p q : ℤ) (h1 : ∀ n, cell d n = 0 ↔ p ≤ n ∧ n ≤ q) :
    ‖∑ n ∈ Finset.Icc p q, c n * AddCircle.fourier n y‖ ≤ M := by
  have h0 := (h1 0).mp (by simp [cell])
  have hq := (h1 (-q)).mp (by rw [cell_neg, (h1 q).mpr ⟨by omega, le_rfl⟩, neg_zero])
  have hp := (h1 (-p)).mp (by rw [cell_neg, (h1 p).mpr ⟨le_rfl, by omega⟩, neg_zero])
  have := h q.toNat
  rw [partialSum_apply, Int.toNat_of_nonneg h0.2] at this
  rwa [show p = -q by omega]

/-- (5.4) `|Z_j| |sin ω| ≤ (C₄ + 2) M`, from the bounds of 5.2 and 5.3. Here `Zp`, `Zm` are the sums
over the cells `j`, `-j` at `y₀`, `bp`, `bm` are the demodulated cells at `y`, and
`ω = 2π j (y - y₀) / d`. -/
theorem sin_bound (Zp Zm bp bm : ℂ) (ω M C₄ : ℝ) (h1 : ‖bp - Zp‖ ≤ C₄ * M) (h2 : ‖bm - Zm‖ ≤ C₄ * M)
    (h3 : ‖Zp + Zm‖ ≤ 2 * M)
    (h4 : ‖Complex.exp (Complex.I * ω) * bp + Complex.exp (-(Complex.I * ω)) * bm‖ ≤ 2 * M) :
    ‖Zp‖ * |Real.sin ω| ≤ (C₄ + 2) * M := by
  have n1 : ‖Complex.exp (Complex.I * ω)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω
  have n2 : ‖Complex.exp (-(Complex.I * ω))‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-ω)
    rw [← this]; congr 2; push_cast; ring
  have e : Zp * (2 * Complex.I * (Real.sin ω : ℂ)) =
      (Complex.exp (Complex.I * ω) * bp + Complex.exp (-(Complex.I * ω)) * bm) -
      Complex.exp (Complex.I * ω) * (bp - Zp) - Complex.exp (-(Complex.I * ω)) * (bm - Zm) -
      Complex.exp (-(Complex.I * ω)) * (Zp + Zm) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show -(ω : ℂ) * Complex.I = -(Complex.I * ω) by ring,
      show (ω : ℂ) * Complex.I = Complex.I * ω by ring]
    linear_combination (Zp * (Complex.exp (-(Complex.I * ω)) - Complex.exp (Complex.I * ω))) * this
  have h5 : ‖Zp * (2 * Complex.I * (Real.sin ω : ℂ))‖ = 2 * (‖Zp‖ * |Real.sin ω|) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]; ring
  have h6 : ‖Zp * (2 * Complex.I * (Real.sin ω : ℂ))‖ ≤ 2 * M + C₄ * M + C₄ * M + 2 * M := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add h4 ?_)) ?_)) ?_)
    · rw [norm_mul, n1, one_mul]; exact h1
    · rw [norm_mul, n2, one_mul]; exact h2
    · rw [norm_mul, n2, one_mul]; exact h3
  rw [h5] at h6
  linarith

/-- (5.5) Only finitely many cells are large: for `ε > 0` the sum of the terms of a pseudofunction
in the cell `j`, at a point `y`, is at least `ε` in absolute value for finitely many `j` only. -/
theorem finite_large (S : PF) (d : ℝ) (hd : 0 < d) (y : 𝕋) (p q : ℤ → ℤ)
    (h1 : ∀ j n, cell d n = j ↔ p j ≤ n ∧ n ≤ q j) (ε : ℝ) (hε : 0 < ε) :
    {j : ℤ | ε ≤ ‖∑ n ∈ Finset.Icc (p j) (q j), S n * AddCircle.fourier n y‖}.Finite := by
  have hpi := Real.two_pi_pos
  set K : ℝ := 2 * Real.pi / d + 1 with hK
  have hK0 : 0 < K := by positivity
  have hS := tendsto_cofinite S
  have hfin : {n : ℤ | ε / (2 * K) ≤ ‖S n‖}.Finite := by
    have := (Metric.tendsto_nhds.mp hS) (ε / (2 * K)) (by positivity)
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun n hn => ?_
    simp only [dist_zero_right, not_lt, Set.mem_ofPred_eq] at hn ⊢
    exact hn
  refine (hfin.image (cell d)).subset fun j hj => ?_
  by_contra hne
  have hsmall : ∀ n ∈ Finset.Icc (p j) (q j), ‖S n * AddCircle.fourier n y‖ ≤ ε / (2 * K) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hc := (h1 j n).mpr hn
    rw [norm_mul,
      show ‖(AddCircle.fourier n y : ℂ)‖ = 1 by
        rw [AddCircle.fourier_apply]; exact Circle.norm_coe _, mul_one]
    by_contra h
    exact hne ⟨n, le_of_lt (not_le.mp h), hc⟩
  have hcard : ((Finset.Icc (p j) (q j)).card : ℝ) ≤ K := by
    by_cases hpq : p j ≤ q j
    · have a1 := (abs_le.mp ((h1 j (q j)).mpr ⟨hpq, le_rfl⟩ ▸ cell_bound d (q j))).2
      have a2 := (abs_le.mp ((h1 j (p j)).mpr ⟨le_rfl, hpq⟩ ▸ cell_bound d (p j))).1
      rw [Int.card_Icc]
      have : ((q j + 1 - p j).toNat : ℤ) = q j + 1 - p j := Int.toNat_of_nonneg (by omega)
      have : (((q j + 1 - p j).toNat : ℤ) : ℝ) = ((q j + 1 - p j : ℤ) : ℝ) := by rw [this]
      push_cast at this
      rw [this, hK]
      have : ((q j : ℝ) - p j) ≤ 2 * Real.pi / d := by
        rw [le_div_iff₀ hd]; linarith
      linarith
    · rw [Finset.Icc_eq_empty hpq, Finset.card_empty, Nat.cast_zero]
      exact hK0.le
  have : ‖∑ n ∈ Finset.Icc (p j) (q j), S n * AddCircle.fourier n y‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hsmall).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ε ≤ ε / 2 := le_trans hj this
  linarith

end Uniq
