/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.MultiplierMean

/-!
# Rules for window functions (PROOF.md, 2)

Two operations give window functions again, with heights that do not depend on the length of the
interval: rescaling, and multiplication by a `C²` function with matching bounds. The last theorem
sums norm-convergent series in the Wiener algebra. The cut-offs of Section 2 and the functions of
Section 5 are built with these rules.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The height of a window function is not negative. -/
theorem IsWindow.height_nonneg {f : ℝ → ℂ} {a ℓ B : ℝ} (h : IsWindow f a ℓ B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound₀ 0)

/-- Rescaling: if `f` is a window function on `[a, a + ℓ]`, then `x ↦ f((x - x₀) / ρ)` is one on the
interval of length `ρ ℓ` that starts at `x₀ + ρ a`, with the same height. -/
theorem IsWindow.rescale {f : ℝ → ℂ} {a ℓ B : ℝ} (h : IsWindow f a ℓ B) (x₀ ρ : ℝ) (hρ : 0 < ρ) :
    IsWindow (fun x => f ((x - x₀) / ρ)) (x₀ + ρ * a) (ρ * ℓ) B := by
  have hd : ∀ g : ℝ → ℂ, (∀ y, DifferentiableAt ℝ g y) →
      deriv (fun x => g ((x - x₀) / ρ)) = fun x => ((ρ⁻¹ : ℝ) : ℂ) * deriv g ((x - x₀) / ρ) := by
    intro g hg
    funext x
    have h1 : HasDerivAt (fun x : ℝ => (x - x₀) / ρ) (1 / ρ) x :=
      ((hasDerivAt_id x).sub_const x₀).div_const ρ
    have h2 := (hg ((x - x₀) / ρ)).hasDerivAt.scomp x h1
    rw [Function.comp_def] at h2
    rw [h2.deriv, Complex.real_smul, one_div]
  have c1 : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using h.contDiff
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have d1 := hd f fun y => h.contDiff.differentiable (by norm_num) y
  have hn : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨h.contDiff.comp (by fun_prop), fun x hx => h.eq_zero _ fun hx' => hx ?_,
    fun x => h.bound₀ _, fun x => ?_, fun x => ?_⟩
  · obtain ⟨p, q⟩ := hx'
    rw [le_div_iff₀ hρ] at p
    rw [div_le_iff₀ hρ] at q
    constructor <;> nlinarith
  · rw [d1]
    simp only [norm_mul, hn]
    calc _ ≤ ρ⁻¹ * (B / ℓ) := mul_le_mul_of_nonneg_left (h.bound₁ _) (by positivity)
      _ = _ := by rw [← div_div, div_div, mul_comm ρ ℓ, ← div_div]; field_simp
  · rw [d1]
    have d2 : deriv (fun x => ((ρ⁻¹ : ℝ) : ℂ) * deriv f ((x - x₀) / ρ)) x =
        ((ρ⁻¹ : ℝ) : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) * deriv (deriv f) ((x - x₀) / ρ)) := by
      have := hd (deriv f) fun y => c1.differentiable (by norm_num) y
      rw [deriv_const_mul_field, this]
    rw [d2]
    simp only [norm_mul, hn]
    calc _ ≤ ρ⁻¹ * (ρ⁻¹ * (B / ℓ ^ 2)) := by
          have := h.bound₂ ((x - x₀) / ρ); gcongr
      _ = _ := by rw [mul_pow]; field_simp

/-- The product of a window function of height `B` and a `C²` function `r` with `|r| ≤ M`,
`|r'| ≤ M / ℓ`, `|r''| ≤ M / ℓ ^ 2` on the interval is a window function of height `4 B M`. -/
theorem IsWindow.mul {f r : ℝ → ℂ} {a ℓ B M : ℝ} (hℓ : 0 < ℓ) (h : IsWindow f a ℓ B)
    (hr : ContDiff ℝ 2 r) (r0 : ∀ x ∈ Icc a (a + ℓ), ‖r x‖ ≤ M)
    (r1 : ∀ x ∈ Icc a (a + ℓ), ‖deriv r x‖ ≤ M / ℓ)
    (r2 : ∀ x ∈ Icc a (a + ℓ), ‖deriv (deriv r) x‖ ≤ M / ℓ ^ 2) :
    IsWindow (fun x => f x * r x) a ℓ (4 * B * M) := by
  have hB := h.height_nonneg
  have hM : 0 ≤ M := (norm_nonneg _).trans (r0 a ⟨le_rfl, by linarith⟩)
  have cd : ∀ g : ℝ → ℂ, ContDiff ℝ 2 g → ContDiff ℝ 1 (deriv g) := by
    intro g hg
    have : ContDiff ℝ (1 + 1) g := by simpa [one_add_one_eq_two] using hg
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have df : ∀ x, DifferentiableAt ℝ f x := fun x => h.contDiff.differentiable (by norm_num) x
  have dr : ∀ x, DifferentiableAt ℝ r x := fun x => hr.differentiable (by norm_num) x
  have df' : ∀ x, DifferentiableAt ℝ (deriv f) x :=
    fun x => (cd f h.contDiff).differentiable (by norm_num) x
  have dr' : ∀ x, DifferentiableAt ℝ (deriv r) x :=
    fun x => (cd r hr).differentiable (by norm_num) x
  have z0 : ∀ x ∉ Icc a (a + ℓ), f x * r x = 0 := fun x hx => by rw [h.eq_zero x hx, zero_mul]
  have e1 : deriv (fun x => f x * r x) = fun x => deriv f x * r x + f x * deriv r x := by
    funext x; exact deriv_fun_mul (df x) (dr x)
  have e2 : ∀ x, deriv (deriv (fun x => f x * r x)) x =
      (deriv (deriv f) x * r x + deriv f x * deriv r x) +
        (deriv f x * deriv r x + f x * deriv (deriv r) x) := by
    intro x
    rw [e1]
    exact (((df' x).hasDerivAt.mul (dr x).hasDerivAt).add
      ((df x).hasDerivAt.mul (dr' x).hasDerivAt)).deriv
  refine ⟨h.contDiff.mul hr, z0, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Icc a (a + ℓ)
    · rw [norm_mul]
      calc _ ≤ B * M := mul_le_mul (h.bound₀ x) (r0 x hx) (norm_nonneg _) hB
        _ ≤ _ := by nlinarith [mul_nonneg hB hM]
    · rw [z0 x hx, norm_zero]; positivity
  · by_cases hx : x ∈ Icc a (a + ℓ)
    · rw [e1]
      have a0 := h.bound₀ x; have a1 := h.bound₁ x; have b0 := r0 x hx; have b1 := r1 x hx
      calc _ ≤ ‖deriv f x‖ * ‖r x‖ + ‖f x‖ * ‖deriv r x‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
        _ ≤ B / ℓ * M + B * (M / ℓ) := by gcongr
        _ = 2 * (B * M / ℓ) := by ring
        _ ≤ _ := by
          have : 0 ≤ B * M / ℓ := by positivity
          rw [show 4 * B * M / ℓ = 4 * (B * M / ℓ) by ring]; linarith
    · rw [deriv_zero_off z0 x hx, norm_zero]; positivity
  · by_cases hx : x ∈ Icc a (a + ℓ)
    · rw [e2]
      have a0 := h.bound₀ x; have a1 := h.bound₁ x; have a2 := h.bound₂ x
      have b0 := r0 x hx; have b1 := r1 x hx; have b2 := r2 x hx
      calc _ ≤ (‖deriv (deriv f) x‖ * ‖r x‖ + ‖deriv f x‖ * ‖deriv r x‖) +
            (‖deriv f x‖ * ‖deriv r x‖ + ‖f x‖ * ‖deriv (deriv r) x‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            · refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
        _ ≤ (B / ℓ ^ 2 * M + B / ℓ * (M / ℓ)) + (B / ℓ * (M / ℓ) + B * (M / ℓ ^ 2)) := by gcongr
        _ = _ := by field_simp; ring
    · rw [deriv_zero_off (deriv_zero_off z0) x hx, norm_zero]; positivity

/-- A norm-convergent series in the Wiener algebra: if `‖f_i‖_A ≤ b_i` and `∑ b_i < ∞`, then `∑ f_i`
is in the algebra, with norm at most `∑ b_i` (from 1.1 with `ι × ℤ`). -/
theorem exists_wiener_sum {ι : Type*} (f : ι → Wiener) (b : ι → ℝ) (hb : Summable b)
    (h : ∀ i, wnorm (f i) ≤ b i) : ∃ G : Wiener, wnorm G ≤ ∑' i, b i ∧
      (∀ x, HasSum (fun i => ev (f i) x) (ev G x)) ∧
      ∀ n, HasSum (fun i => coeff (f i) n) (coeff G n) := by
  have s0 : Summable fun i => wnorm (f i) :=
    Summable.of_nonneg_of_le (fun i => wnorm_nonneg _) h hb
  have s1 : Summable fun p : ι × ℤ => ‖coeff (f p.1) p.2‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun i => summable_norm_coeff (f i), s0⟩
  obtain ⟨G, g1, g2, g3⟩ := exists_wiener_of_series (fun p : ι × ℤ => coeff (f p.1) p.2)
    (fun p => p.2) s1
  refine ⟨G, g1.trans ?_, fun x => ?_, fun n => ?_⟩
  · rw [s1.tsum_prod' fun i => summable_norm_coeff (f i)]
    exact s0.tsum_le_tsum h hb
  · exact (g2 x).prod_fiberwise fun i => hasSum_ev (f i) x
  · refine (g3 n).prod_fiberwise fun i => ?_
    exact hasSum_ite_eq n _ |>.congr_fun fun k => by
      by_cases hk : k = n <;> simp [hk]

end Uniq
