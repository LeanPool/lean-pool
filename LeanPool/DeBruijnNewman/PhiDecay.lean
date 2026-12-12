/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Kernel
public import LeanPool.DeBruijnNewman.Basic

/-!
# Decay of `Φ` (milestone A1)

`0 < Φ(u) ≤ C e^{9u} e^{−π e^{4u}}` for `u ≥ 0`, so every kernel `e^{b u²} Φ(u)` is admissible;
hence `H_t` is entire and `H_t(0) > 0`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

lemma summable_pow_four_exp_neg_pi :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos)
  have h2 := h.mul_left (Real.exp Real.pi)
  refine h2.congr (fun n ↦ ?_)
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-- The constant in the bound for `Φ`. -/
def ΦC : ℝ := 2 * Real.pi ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)

lemma φterm_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    φterm u n ≤ 2 * Real.pi ^ 2 * Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)) *
      (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) := by
  unfold φterm
  have hB : 0 ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) := by positivity
  have hE : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) ≤
      Real.exp (-Real.pi * Real.exp (4 * u)) * Real.exp (-Real.pi * n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hpi : 0 < Real.pi := Real.pi_pos
    have key : Real.exp (4 * u) + n ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) := by
      have h1 : 0 ≤ (2 * (n : ℝ) + (n : ℝ) ^ 2) * (Real.exp (4 * u) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    nlinarith
  calc (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
        * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
      ≤ (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u))
        * (Real.exp (-Real.pi * Real.exp (4 * u)) * Real.exp (-Real.pi * n)) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Upper bound for `Φ`.** -/
lemma Φ_le {u : ℝ} (hu : 0 ≤ u) :
    Φ u ≤ ΦC * Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)) := by
  rw [Φ_eq_tsum, ΦC]
  calc ∑' n, φterm u n
      ≤ ∑' n : ℕ, 2 * Real.pi ^ 2 * Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)) *
          (((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * n)) :=
        (summable_φterm u).tsum_le_tsum (φterm_le hu)
          (summable_pow_four_exp_neg_pi.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

lemma measurable_Φ : Measurable Φ := by
  have h : Tendsto (fun N : ℕ ↦ fun u ↦ ∑ n ∈ Finset.range N, φterm u n) atTop (𝓝 Φ) := by
    rw [tendsto_pi_nhds]
    intro u
    exact (summable_φterm u).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) h
  refine Finset.measurable_sum _ (fun n _ ↦ ?_)
  have : Continuous (fun u ↦ φterm u n) := by
    unfold φterm
    fun_prop
  exact this.measurable

/-- A polynomial of degree at most `2` minus `π e^{4u}` is bounded by `C − u` on `[0, ∞)`. -/
lemma exists_poly_sub_doubleExp_le (A B : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → A * u ^ 2 + B * u - Real.pi * Real.exp (4 * u) ≤ C - u := by
  set M := |A| + |B| + 1 with hM
  have hM0 : 0 < M := by positivity
  set U := M / 16 + 1 with hU
  refine ⟨M * U ^ 2 + M * U, fun u hu ↦ ?_⟩
  have hcube : 32 * u ^ 3 ≤ Real.pi * Real.exp (4 * u) := by
    have h1 := Real.pow_div_factorial_le_exp (x := 4 * u) (by linarith) 3
    have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h1
    have hpi := Real.pi_gt_three
    have hu3 : 0 ≤ u ^ 3 := by positivity
    nlinarith
  have hA : A * u ^ 2 ≤ |A| * u ^ 2 := by
    have := le_abs_self A
    have hu2 : 0 ≤ u ^ 2 := by positivity
    nlinarith
  have hB : B * u + u ≤ (|B| + 1) * u := by
    have := le_abs_self B
    nlinarith
  have hq :
      A * u ^ 2 + B * u - Real.pi * Real.exp (4 * u) + u ≤ M * u ^ 2 + M * u - 32 * u ^ 3 := by
    have hu2 : 0 ≤ u ^ 2 := by positivity
    have h1 : |A| * u ^ 2 ≤ M * u ^ 2 := by
      have : |A| ≤ M := by rw [hM]; linarith [abs_nonneg B]
      nlinarith
    have h2 : (|B| + 1) * u ≤ M * u := by
      have : |B| + 1 ≤ M := by rw [hM]; linarith [abs_nonneg A]
      nlinarith
    linarith
  rcases le_or_gt u U with huU | huU
  · have h1 : M * u ^ 2 ≤ M * U ^ 2 := by
      have : u ^ 2 ≤ U ^ 2 := by gcongr
      nlinarith
    have h2 : M * u ≤ M * U := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := by positivity
    linarith
  · have hu1 : 1 ≤ u := by
      have : 1 ≤ U := by rw [hU]; linarith
      linarith
    have h1 : M * u ≤ M * u ^ 2 := by
      have : 0 ≤ M * u * (u - 1) :=
        mul_nonneg (mul_nonneg hM0.le (by linarith)) (by linarith)
      nlinarith
    have h2 : 2 * M ≤ 32 * u := by
      have : M / 16 < u := by linarith
      linarith
    have h3 : 2 * M * u ^ 2 ≤ 32 * u ^ 3 := by
      have hu2 : 0 ≤ u ^ 2 := by positivity
      nlinarith
    have hC : 0 ≤ M * U ^ 2 + M * U := by positivity
    linarith

lemma integrableOn_exp_poly_sub_doubleExp (A B : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (A * u ^ 2 + B * u - Real.pi * Real.exp (4 * u))) (Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_poly_sub_doubleExp_le A B
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp C)).mono' ?_ ?_
  · exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hC u (le_of_lt hu)
    linarith

/-- **Admissibility** of `e^{b u²} Φ(u)`, for every real `b`. -/
theorem admissible_expSq_Φ (b : ℝ) : Admissible (fun u ↦ Real.exp (b * u ^ 2) * Φ u) := by
  refine ⟨(Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_id.pow_const 2))).mul measurable_Φ, fun R ↦ ?_⟩
  refine ((integrableOn_exp_poly_sub_doubleExp b (9 + R)).const_mul ΦC).mono' ?_ ?_
  · exact ((((Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_id.pow_const 2))).mul measurable_Φ).abs).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hΦ := Φ_pos hu0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos (mul_pos (Real.exp_pos _) hΦ)]
    calc Real.exp (b * u ^ 2) * Φ u * Real.exp (R * u)
        ≤ Real.exp (b * u ^ 2) * (ΦC * Real.exp (9 * u) * Real.exp (-Real.pi * Real.exp (4 * u)))
          * Real.exp (R * u) := by gcongr; exact Φ_le hu0
      _ = ΦC * Real.exp (b * u ^ 2 + (9 + R) * u - Real.pi * Real.exp (4 * u)) := by
          rw [show b * u ^ 2 + (9 + R) * u - Real.pi * Real.exp (4 * u)
              = b * u ^ 2 + 9 * u + (-Real.pi * Real.exp (4 * u)) + R * u by ring,
            Real.exp_add, Real.exp_add, Real.exp_add]
          ring

/-- `H_t` is the cosine transform of the kernel `e^{t u²} Φ(u)`. -/
lemma H_eq_cosT (t : ℝ) : H t = cosT (fun u ↦ Real.exp (t * u ^ 2) * Φ u) := rfl

/-- The integrand in the definition of `H` is integrable on `(0, ∞)` for all `t`
and `z`. So `H t z` is its integral, not the value `0` that the Bochner integral takes on a
function that is not integrable. -/
theorem integrableOn_H_integrand (t : ℝ) (z : ℂ) :
    IntegrableOn (fun u : ℝ ↦ ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u))
      (Ioi 0) :=
  integrableOn_cos_kernel (admissible_expSq_Φ t) z

/-- **A1.** `H_t` is entire. -/
theorem differentiable_H (t : ℝ) : Differentiable ℂ (H t) := by
  rw [H_eq_cosT]
  exact differentiable_cosT (admissible_expSq_Φ t)

/-- **A1.** `H_t(0)` is real and positive. -/
theorem H_zero_pos (t : ℝ) : 0 < (H t 0).re ∧ (H t 0).im = 0 := by
  rw [H_eq_cosT]
  exact cosT_zero_pos (admissible_expSq_Φ t) (fun u hu ↦ mul_pos (Real.exp_pos _) (Φ_pos hu.le))

lemma H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  intro h
  have := (H_zero_pos t).1
  rw [h, zero_re] at this
  exact lt_irrefl 0 this

/-- The heat transform is nonzero as a function for every real time. -/
lemma H_ne_zero (t : ℝ) : H t ≠ 0 := fun h ↦ H_zero_ne_zero t (congrFun h 0)

end DBN
