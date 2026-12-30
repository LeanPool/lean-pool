/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Cells

/-!
# The demodulated cells and their derivatives (PROOF.md, 5.2)

Let the partial sums of a series be at most `M` at `y₀ < y₁`, and let `d = 2 (y₁ - y₀) ≤ 2`. The
part of the series in the cell `j`, divided by `exp (2π i j (x - y₀) / d)`, is a slowly varying
function `b_j`, in Lean `bb`. By Abel summation (4.2), `|b_j'| ≤ C M / d`, `|b_j''| ≤ C M / d ^ 2`
and `|b_j - b_j(y₀)| ≤ C M` for `|x - y₀| ≤ d`, with `C = 1216` (`bb_bounds`).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- (5.2), scaled: the bound from Abel summation (4.2) for one cell. With `t_n = n d - 2π j`,
`|v| ≤ 1` and `ν = 1, 2`, the sum of `(i t_n) ^ ν exp (i t_n v) c(n) exp (i n y₀)` over the cell `j`
is at most `1216 M`. -/
theorem cell_core (c : ℤ → ℂ) (y₀ y₁ M d : ℝ) (hy : y₀ < y₁) (hd : d = 2 * (y₁ - y₀)) (hd2 : d ≤ 2)
    (h₀ : ∀ N : ℕ, ‖partialSum c N (y₀ : 𝕋)‖ ≤ M) (h₁ : ∀ N : ℕ, ‖partialSum c N (y₁ : 𝕋)‖ ≤ M)
    (j p q : ℤ) (hb : ∀ n : ℤ, p ≤ n → n ≤ q → |(n : ℝ) * d - 2 * Real.pi * j| ≤ Real.pi)
    (v : ℝ) (hv : |v| ≤ 1) (ν : ℕ) (hν : ν = 1 ∨ ν = 2) :
    ‖∑ n ∈ Finset.Icc p q, (Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ)) ^ ν *
      Complex.exp (Complex.I * (((n * d - 2 * Real.pi * j : ℝ) : ℂ) * v)) *
        (c n * AddCircle.fourier n (y₀ : 𝕋))‖ ≤ 1216 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h₀ 0)
  have hd0 : 0 < d := by rw [hd]; linarith
  by_cases hpq : p ≤ q
  swap
  · rw [Finset.Icc_eq_empty hpq, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) hM
  obtain ⟨g, g1, g2, g3⟩ := mult_bounds v hv ν hν
  let t : ℤ → ℝ := fun n => n * d - 2 * Real.pi * j
  let θ : ℤ → ℂ := fun n => if p ≤ n ∧ n ≤ q then g (t n) else 0
  set L : ℕ := max p.natAbs q.natAbs with hL
  have hθ : ∀ n : ℤ, (L : ℤ) < |n| → θ n = 0 := by
    intro n hn
    simp only [θ]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have : (L : ℤ) = max |p| |q| := by rw [hL]; push_cast [Int.natCast_natAbs]; rfl
    rw [this] at hn
    rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hn <;>
      simp only [max_lt_iff] at hn <;>
      [have := le_abs_self q; have := neg_abs_le p] <;> omega
  have A := abel_shift c y₀ y₁ M hy.le h₀ h₁ θ L hθ
  obtain ⟨V1, V2⟩ := cut_sums (fun n => g (t n)) p q hpq 8 (26 * d) (by positivity)
    (fun n h1 h2 => g2 _ (hb n h1 h2))
    (fun n h1 h2 => by
      refine (g3 _ _ (hb _ (by omega) (by omega)) (hb _ h1 h2.le)).trans (le_of_eq ?_)
      push_cast [t]
      rw [show ((n : ℝ) + 1) * d - 2 * Real.pi * j - (n * d - 2 * Real.pi * j) = d by ring,
        abs_of_pos hd0])
    (Finset.Icc (-(L : ℤ) - 1) L)
  obtain ⟨-, V3⟩ := cut_sums (fun n => g (t n)) p q hpq 8 (26 * d) (by positivity)
    (fun n h1 h2 => g2 _ (hb n h1 h2))
    (fun n h1 h2 => by
      refine (g3 _ _ (hb _ (by omega) (by omega)) (hb _ h1 h2.le)).trans (le_of_eq ?_)
      push_cast [t]
      rw [show ((n : ℝ) + 1) * d - 2 * Real.pi * j - (n * d - 2 * Real.pi * j) = d by ring,
        abs_of_pos hd0])
    (Finset.Icc (-(L : ℤ)) L)
  -- `(q - p) d ≤ 2 π`
  have hlen : ((q : ℝ) - p) * d ≤ 2 * Real.pi := by
    have a1 := (abs_le.mp (hb q hpq le_rfl)).2
    have a2 := (abs_le.mp (hb p le_rfl hpq)).1
    linarith
  have hpi := Real.pi_le_four
  have hqp : (0 : ℝ) ≤ q - p := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith
  -- the sum in `abel_shift` is the sum over the cell
  have e : ∑ n ∈ Finset.Icc p q, (Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ)) ^ ν *
      Complex.exp (Complex.I * (((n * d - 2 * Real.pi * j : ℝ) : ℂ) * v)) *
        (c n * AddCircle.fourier n (y₀ : 𝕋)) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) L, θ n * (Complex.exp (n * (2 * (y₁ - y₀)) * Complex.I) - 1) *
        (c n * AddCircle.fourier n (y₀ : 𝕋)) := by
    have hsub : Finset.Icc p q ⊆ Finset.Icc (-(L : ℤ)) L := by
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      simp only [θ]
      rw [ite_eq_left hn]
      congr 1
      rw [← g1 _ (hb n hn.1 hn.2)]
      congr 2
      have : Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ) =
          n * (2 * (y₁ - y₀)) * Complex.I + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hd]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro n _ hn
      rw [Finset.mem_Icc] at hn
      simp only [θ]
      rw [ite_eq_right hn]; ring
  rw [e]
  refine A.trans ?_
  have B1 : ∑ n ∈ Finset.Icc (-(L : ℤ) - 1) L, ‖θ (n + 1) - θ n‖ ≤ 224 := by
    refine V1.trans ?_
    nlinarith
  have B2 : 2 * (y₁ - y₀) * ∑ n ∈ Finset.Icc (-(L : ℤ)) L, ‖θ n‖ ≤ 80 := by
    rw [← hd]
    calc _ ≤ d * (((q : ℝ) - p + 1) * 8) := mul_le_mul_of_nonneg_left V3 hd0.le
      _ ≤ 80 := by nlinarith
  calc _ ≤ 4 * M * (224 + 80) := mul_le_mul_of_nonneg_left (add_le_add B1 B2) (by positivity)
    _ = _ := by ring

/-- The demodulated cell `b_j`: the sum of `c(n) exp (i n x)` over `p ≤ n ≤ q`, divided by
`exp (2π i j (x - y₀) / d)`. -/
noncomputable def bb (c : ℤ → ℂ) (y₀ d : ℝ) (j p q : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc p q, (c n * AddCircle.fourier n (y₀ : 𝕋)) *
    Complex.exp ((Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ) / d) * ((x - y₀ : ℝ) : ℂ))

/-- The demodulated cell is a `C²` function. -/
theorem bb_contDiff (c : ℤ → ℂ) (y₀ d : ℝ) (j p q : ℤ) : ContDiff ℝ 2 (bb c y₀ d j p q) := by
  unfold bb
  refine ContDiff.sum fun n _ => contDiff_const.mul (ContDiff.cexp (contDiff_const.mul ?_))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The derivative of `∑ a_n exp (w_n (x - y₀))` is `∑ a_n w_n exp (w_n (x - y₀))`. -/
theorem sum_deriv (s : Finset ℤ) (a w : ℤ → ℂ) (y₀ : ℝ) :
    deriv (fun x : ℝ => ∑ n ∈ s, a n * Complex.exp (w n * ((x - y₀ : ℝ) : ℂ))) =
      fun x : ℝ => ∑ n ∈ s, (a n * w n) * Complex.exp (w n * ((x - y₀ : ℝ) : ℂ)) := by
  funext x
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.fun_sum fun n _ => ?_
  have h1 : HasDerivAt (fun x : ℝ => w n * ((x - y₀ : ℝ) : ℂ)) (w n) x := by
    simpa using (((hasDerivAt_id x).sub_const y₀).ofReal_comp).const_mul (w n)
  have := h1.cexp.const_mul (a n)
  convert this using 1; ring

/-- (5.2) The bounds for the demodulated cell: `|b_j'| ≤ 1216 M / d`, `|b_j''| ≤ 1216 M / d ^ 2` and
`|b_j - b_j(y₀)| ≤ 1216 M` for `|x - y₀| ≤ d`. -/
theorem bb_bounds (c : ℤ → ℂ) (y₀ y₁ M d : ℝ) (hy : y₀ < y₁) (hd : d = 2 * (y₁ - y₀)) (hd2 : d ≤ 2)
    (h₀ : ∀ N : ℕ, ‖partialSum c N (y₀ : 𝕋)‖ ≤ M) (h₁ : ∀ N : ℕ, ‖partialSum c N (y₁ : 𝕋)‖ ≤ M)
    (j p q : ℤ) (hb : ∀ n : ℤ, p ≤ n → n ≤ q → |(n : ℝ) * d - 2 * Real.pi * j| ≤ Real.pi)
    (x : ℝ) (hx : |x - y₀| ≤ d) :
    ‖deriv (bb c y₀ d j p q) x‖ ≤ 1216 * M / d ∧
    ‖deriv (deriv (bb c y₀ d j p q)) x‖ ≤ 1216 * M / d ^ 2 ∧
    ‖bb c y₀ d j p q x - bb c y₀ d j p q y₀‖ ≤ 1216 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h₀ 0)
  have hd0 : 0 < d := by rw [hd]; linarith
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hv : ∀ x : ℝ, |x - y₀| ≤ d → |(x - y₀) / d| ≤ 1 := fun x hx => by
    rw [abs_div, abs_of_pos hd0, div_le_one hd0]; exact hx
  have nd : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd0.le]
  have D1 : ∀ x : ℝ, |x - y₀| ≤ d → ‖deriv (bb c y₀ d j p q) x‖ ≤ 1216 * M / d := by
    intro x hx
    have := cell_core c y₀ y₁ M d hy hd hd2 h₀ h₁ j p q hb _ (hv x hx) 1 (Or.inl rfl)
    unfold bb
    rw [sum_deriv, le_div_iff₀ hd0]
    refine le_trans (le_of_eq ?_) this
    refine (congrArg₂ (· * ·) rfl nd.symm).trans ?_
    simp only []
    rw [← norm_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ) / d * ((x - y₀ : ℝ) : ℂ) =
        Complex.I * (((n * d - 2 * Real.pi * j : ℝ) : ℂ) * (((x - y₀) / d : ℝ) : ℂ)) := by
      push_cast; field_simp
    rw [e, pow_one]; field_simp
  refine ⟨D1 x hx, ?_, ?_⟩
  · have := cell_core c y₀ y₁ M d hy hd hd2 h₀ h₁ j p q hb _ (hv x hx) 2 (Or.inr rfl)
    unfold bb
    rw [sum_deriv, sum_deriv, le_div_iff₀ (by positivity)]
    have nd2 : ‖(d : ℂ) ^ 2‖ = d ^ 2 := by rw [norm_pow, nd]
    refine le_trans (le_of_eq ?_) this
    refine (congrArg₂ (· * ·) rfl nd2.symm).trans ?_
    simp only []
    rw [← norm_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ) / d * ((x - y₀ : ℝ) : ℂ) =
        Complex.I * (((n * d - 2 * Real.pi * j : ℝ) : ℂ) * (((x - y₀) / d : ℝ) : ℂ)) := by
      push_cast; field_simp
    rw [e]; field_simp
  · have hconv : Convex ℝ (Icc (y₀ - d) (y₀ + d)) := convex_Icc _ _
    have mem : ∀ z : ℝ, z ∈ Icc (y₀ - d) (y₀ + d) → |z - y₀| ≤ d := fun z hz =>
      abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hx' := abs_le.mp hx
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := bb c y₀ d j p q) (C := 1216 * M / d)
      (fun z _ => (bb_contDiff c y₀ d j p q).differentiable (by norm_num) z)
      (fun z hz => D1 z (mem z hz)) (x := y₀) (y := x) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    calc _ ≤ 1216 * M / d * d := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by field_simp

end Uniq
