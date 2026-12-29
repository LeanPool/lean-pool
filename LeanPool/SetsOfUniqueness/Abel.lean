/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import LeanPool.SetsOfUniqueness.Defs

/-!
# Abel summation (PROOF.md, 4)

If the symmetric partial sums of a trigonometric series are at most `M` at a point, then its terms
with the frequencies `±n`, weighted by `θ(n)`, add up to at most `2 M` times the total variation of
`θ` (4.1). If they are at most `M` at two points `y₀ ≤ y₁`, the series is nearly invariant under the
translation by `2 (y₁ - y₀)` (4.2). The second estimate bounds the derivatives of the cells in 5.2.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The partial sum of order `N + 1` adds the two terms with the frequencies `±(N + 1)`. -/
theorem partialSum_succ (c : ℤ → ℂ) (N : ℕ) (y : 𝕋) :
    partialSum c (N + 1) y = partialSum c N y +
      (c ((N + 1 : ℕ) : ℤ) * AddCircle.fourier ((N + 1 : ℕ) : ℤ) y +
        c (-((N + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((N + 1 : ℕ) : ℤ)) y) := by
  rw [partialSum_apply, partialSum_apply]
  have h : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (((N + 1 : ℕ) : ℤ)) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
  rw [h, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]; push_cast; omega
  · simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega

/-- Summation by parts: the sum of `θ(n)` times the terms with the frequencies `±n`, `1 ≤ n ≤ K`, is
the sum of `θ(n) - θ(n + 1)` times the partial sums `s_n`, plus `θ(K + 1) s_K - θ(1) s_0`. -/
theorem abel_id (c : ℤ → ℂ) (y : 𝕋) (θ : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, θ n * (c n * AddCircle.fourier n y + c (-n) * AddCircle.fourier (-n) y) =
      θ (K + 1) * partialSum c K y - θ 1 * partialSum c 0 y +
        ∑ n ∈ Finset.Icc 1 K, (θ n - θ (n + 1)) * partialSum c n y := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
      partialSum_succ c K y]
    ring

/-- (4.1) Abel summation at one point: if the partial sums at `y` are at most `M`, the terms with
the frequencies `±n`, times `θ(n)`, add up to at most `2 M` times the total variation of `θ`. -/
theorem abel_symm (c : ℤ → ℂ) (y : 𝕋) (M : ℝ) (h : ∀ N : ℕ, ‖partialSum c N y‖ ≤ M)
    (θ : ℕ → ℂ) (L : ℕ) (hθ : ∀ n, L < n → θ n = 0) :
    ‖∑ n ∈ Finset.Icc 1 L, θ n * (c n * AddCircle.fourier n y +
        c (-n) * AddCircle.fourier (-n) y)‖ ≤
      2 * M * ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  have h1 : ∀ K : ℕ, θ 1 = ∑ n ∈ Finset.Icc 1 K, (θ n - θ (n + 1)) + θ (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_Icc_succ_top (by omega)]; rw [ih]; ring
  have h2 : ‖θ 1‖ ≤ ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ := by
    rw [h1 L, hθ (L + 1) (by omega), add_zero]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => norm_sub_rev _ _))
  rw [abel_id, hθ (L + 1) (by omega), zero_mul, zero_sub]
  have h3 : ‖∑ n ∈ Finset.Icc 1 L, (θ n - θ (n + 1)) * partialSum c n y‖ ≤
      M * ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_sub_rev, mul_comm]
    exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)
  calc _ ≤ ‖-(θ 1 * partialSum c 0 y)‖ + _ := norm_add_le _ _
    _ ≤ (∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖) * M +
        M * ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ := by
      refine add_le_add ?_ h3
      rw [norm_neg, norm_mul]
      exact mul_le_mul h2 (h 0) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by ring

/-- `|exp (i x)| = 1` for real `x`. -/
theorem norm_exp_real (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- One half of (4.2): the estimate for the frequencies `σ n`, `n ≥ 1`, of one sign `σ = ±1`. -/
theorem abel_half (c : ℤ → ℂ) (y₀ y₁ M : ℝ) (hy : y₀ ≤ y₁) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h₀ : ∀ N : ℕ, ‖partialSum c N (y₀ : 𝕋)‖ ≤ M) (h₁ : ∀ N : ℕ, ‖partialSum c N (y₁ : 𝕋)‖ ≤ M)
    (θ : ℕ → ℂ) (L : ℕ) (hθ : ∀ n, L < n → θ n = 0) :
    ‖∑ n ∈ Finset.Icc 1 L, θ n *
        (Complex.exp (((σ * n : ℤ) : ℂ) * (2 * (y₁ - y₀)) * Complex.I) - 1) *
        (c (σ * n) * AddCircle.fourier (σ * n) (y₀ : 𝕋))‖ ≤
      2 * M * (2 * ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ +
        (y₁ - y₀) * ∑ n ∈ Finset.Icc 1 L, ‖θ n‖) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h₀ 0)
  set a : ℝ := y₁ - y₀ with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  let θ' : ℕ → ℂ := fun n => θ n * Complex.exp (((σ * n : ℤ) : ℂ) * a * Complex.I)
  have e : ∑ n ∈ Finset.Icc 1 L, θ n *
        (Complex.exp (((σ * n : ℤ) : ℂ) * (2 * (y₁ - y₀)) * Complex.I) - 1) *
        (c (σ * n) * AddCircle.fourier (σ * n) (y₀ : 𝕋)) =
      ∑ n ∈ Finset.Icc 1 L, θ' n * (c n * AddCircle.fourier n (y₁ : 𝕋) +
          c (-n) * AddCircle.fourier (-n) (y₁ : 𝕋)) -
      ∑ n ∈ Finset.Icc 1 L, θ n * (c n * AddCircle.fourier n (y₀ : 𝕋) +
          c (-n) * AddCircle.fourier (-n) (y₀ : 𝕋)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hy1 : (y₁ : ℂ) = y₀ + a := by rw [ha]; push_cast; ring
    simp only [θ', fourier_coe_two_pi]
    rw [hy1]
    rcases hσ with rfl | rfl
    · simp only [one_mul, Int.cast_natCast, Int.cast_neg]
      have e1 : Complex.exp (n * (2 * ((y₀ : ℂ) + a - y₀)) * Complex.I) *
          Complex.exp (n * y₀ * Complex.I) =
          Complex.exp (n * a * Complex.I) * Complex.exp (n * ((y₀ : ℂ) + a) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have e2 : Complex.exp (n * a * Complex.I) * Complex.exp (-n * ((y₀ : ℂ) + a) * Complex.I) =
          Complex.exp (-n * y₀ * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (θ n * c n) * e1 - (θ n * c (-n)) * e2
    · simp only [neg_mul, one_mul, Int.cast_natCast, Int.cast_neg]
      have e1 : Complex.exp (-(n * (2 * ((y₀ : ℂ) + a - y₀)) * Complex.I)) *
          Complex.exp (-(n * y₀ * Complex.I)) =
          Complex.exp (-(n * a * Complex.I)) * Complex.exp (-(n * ((y₀ : ℂ) + a) * Complex.I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have e2 : Complex.exp (-(n * a * Complex.I)) * Complex.exp (n * ((y₀ : ℂ) + a) * Complex.I) =
          Complex.exp (n * y₀ * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (θ n * c (-n)) * e1 - (θ n * c n) * e2
  have hθ' : ∀ n, L < n → θ' n = 0 := fun n hn => by simp only [θ', hθ n hn, zero_mul]
  have b1 := abel_symm c (y₁ : 𝕋) M h₁ θ' L hθ'
  have b2 := abel_symm c (y₀ : 𝕋) M h₀ θ L hθ
  have b3 : ∑ n ∈ Finset.Icc 1 L, ‖θ' (n + 1) - θ' n‖ ≤
      ∑ n ∈ Finset.Icc 1 L, ‖θ (n + 1) - θ n‖ + a * ∑ n ∈ Finset.Icc 1 L, ‖θ n‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have e3 : θ' (n + 1) - θ' n =
        (θ (n + 1) - θ n) * Complex.exp (((σ * (n + 1 : ℕ) * a : ℝ) : ℂ) * Complex.I) +
        θ n * (Complex.exp (((σ * n * a : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((σ * a : ℝ) : ℂ)) - 1)) := by
      simp only [θ']
      have : Complex.exp (((σ * (n + 1 : ℕ) : ℤ) : ℂ) * a * Complex.I) =
          Complex.exp (((σ * n * a : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((σ * a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h5 : Complex.exp (((σ * (n + 1 : ℕ) * a : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((σ * n * a : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((σ * a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h6 : Complex.exp (((σ * n : ℤ) : ℂ) * a * Complex.I) =
          Complex.exp (((σ * n * a : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      rw [this, h5, h6]; ring
    rw [e3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_exp_real, mul_one]
    · rw [norm_mul, norm_mul, norm_exp_real, one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rcases hσ with rfl | rfl <;> simp [abs_of_nonneg ha0]
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 2 * M)
  linarith

/-- A sum over `-L ≤ n ≤ L` is the term at `0` plus the sums over `n > 0` and over `n < 0`. -/
theorem sum_Icc_int_split (f : ℤ → ℂ) (L : ℕ) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) L, f n =
      f 0 + ∑ n ∈ Finset.Icc 1 L, f n + ∑ n ∈ Finset.Icc 1 L, f (-n) := by
  induction L with
  | zero => simp
  | succ N ih =>
    have h : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (((N + 1 : ℕ) : ℤ)) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [h, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    · ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega

/-- (4.2) Two points with bounded partial sums: near-invariance under the translation by
`d = 2 (y₁ - y₀)`. The terms at `y₀` times `exp (i n d) - 1`, weighted by `θ`, add up to at most
`4 M (V + d A)`, where `V` is the total variation and `A` the `ℓ¹` norm of `θ`. -/
theorem abel_shift (c : ℤ → ℂ) (y₀ y₁ M : ℝ) (hy : y₀ ≤ y₁)
    (h₀ : ∀ N : ℕ, ‖partialSum c N (y₀ : 𝕋)‖ ≤ M) (h₁ : ∀ N : ℕ, ‖partialSum c N (y₁ : 𝕋)‖ ≤ M)
    (θ : ℤ → ℂ) (L : ℕ) (hθ : ∀ n : ℤ, (L : ℤ) < |n| → θ n = 0) :
    ‖∑ n ∈ Finset.Icc (-(L : ℤ)) L, θ n * (Complex.exp (n * (2 * (y₁ - y₀)) * Complex.I) - 1) *
        (c n * AddCircle.fourier n (y₀ : 𝕋))‖ ≤
      4 * M * (∑ n ∈ Finset.Icc (-(L : ℤ) - 1) L, ‖θ (n + 1) - θ n‖ +
        2 * (y₁ - y₀) * ∑ n ∈ Finset.Icc (-(L : ℤ)) L, ‖θ n‖) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h₀ 0)
  rw [sum_Icc_int_split]
  have p := abel_half c y₀ y₁ M hy 1 (Or.inl rfl) h₀ h₁ (fun n => θ n) L
    fun n hn => hθ n (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn)
  have q := abel_half c y₀ y₁ M hy (-1) (Or.inr rfl) h₀ h₁ (fun n => θ (-n)) L
    fun n hn => hθ (-n) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hn)
  simp only [one_mul, neg_mul] at p q
  -- the two variation sums and the two l1 sums are parts of the ones in the statement
  have v1 : ∑ n ∈ Finset.Icc 1 L, ‖θ ((n + 1 : ℕ) : ℤ) - θ n‖ +
      ∑ n ∈ Finset.Icc 1 L, ‖θ (-((n + 1 : ℕ) : ℤ)) - θ (-n)‖ ≤
      ∑ n ∈ Finset.Icc (-(L : ℤ) - 1) L, ‖θ (n + 1) - θ n‖ := by
    have a1 : ∑ n ∈ Finset.Icc 1 L, ‖θ ((n + 1 : ℕ) : ℤ) - θ n‖ =
        ∑ n ∈ (Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)), ‖θ (n + 1) - θ n‖ := by
      rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
      exact Finset.sum_congr rfl fun n _ => by push_cast; rfl
    have a2 : ∑ n ∈ Finset.Icc 1 L, ‖θ (-((n + 1 : ℕ) : ℤ)) - θ (-n)‖ =
        ∑ n ∈ (Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ) - 1), ‖θ (n + 1) - θ n‖ := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_sub_rev]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
    rw [a1, a2, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ <;> omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image, Finset.mem_Icc] at hx hx'
      obtain ⟨n, hn, rfl⟩ := hx
      obtain ⟨n', hn', h⟩ := hx'
      omega
  have v2 : ∑ n ∈ Finset.Icc 1 L, ‖θ (n : ℤ)‖ + ∑ n ∈ Finset.Icc 1 L, ‖θ (-(n : ℤ))‖ ≤
      ∑ n ∈ Finset.Icc (-(L : ℤ)) L, ‖θ n‖ := by
    have a1 : ∑ n ∈ Finset.Icc 1 L, ‖θ (n : ℤ)‖ =
        ∑ n ∈ (Finset.Icc 1 L).image (fun n : ℕ => (n : ℤ)), ‖θ n‖ := by
      rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    have a2 : ∑ n ∈ Finset.Icc 1 L, ‖θ (-(n : ℤ))‖ =
        ∑ n ∈ (Finset.Icc 1 L).image (fun n : ℕ => -(n : ℤ)), ‖θ n‖ := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    rw [a1, a2, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ <;> omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image, Finset.mem_Icc] at hx hx'
      obtain ⟨n, hn, rfl⟩ := hx
      obtain ⟨n', hn', h⟩ := hx'
      omega
  have z : θ 0 * (Complex.exp ((0 : ℤ) * (2 * ((y₁ : ℂ) - y₀)) * Complex.I) - 1) *
        (c 0 * AddCircle.fourier 0 (y₀ : 𝕋)) = 0 := by simp
  have hs0 : 0 ≤ ∑ n ∈ Finset.Icc (-(L : ℤ)) L, ‖θ n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [z, zero_add]
  refine (norm_add_le _ _).trans ((add_le_add p q).trans ?_)
  have w1 := mul_le_mul_of_nonneg_left v1 (by positivity : 0 ≤ 4 * M)
  have w2 := mul_le_mul_of_nonneg_left v2
    (mul_nonneg (by positivity : 0 ≤ 2 * M) (sub_nonneg.mpr hy))
  have w3 : 0 ≤ M * ((y₁ - y₀) * ∑ n ∈ Finset.Icc (-(L : ℤ)) L, ‖θ n‖) :=
    mul_nonneg hM (mul_nonneg (sub_nonneg.mpr hy) hs0)
  nlinarith [w1, w2, w3]

end Uniq
