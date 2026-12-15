/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Bernstein
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Borell.Derivatives
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Borell's function: concavity, correlation, and means

Facts about Borell's function `J_t(x, y)` (`SoS.Gaussian.Borell.kernel t x y`) at real arguments:

* `J_t` is concave in each variable (`SoS.MIS.concaveOn_kernel_x`), since `J_xx < 0`; so the
  tensor Bernstein polynomial of its grid values lies below it on the box
  (`SoS.MIS.tensor_le_kernel`).
* Raising the correlation from `u` to `v` raises `J` by at most `(arcsin v - arcsin u)/(2π)`
  (`SoS.MIS.kernel_sub_kernel_le`), since `∂_t J_t = φ_t(z, w) ≤ 1/(2π √(1 - t²))`.
* Moving the means towards `1/2`: `J_t(a + (1 - 2a) μ, a + (1 - 2a) ν) - J_t(μ, ν) ≤
  a (1 - 2 min(μ, ν))` (`SoS.MIS.kernel_mean_shift`), along the segment with
  `J_x + J_y ≤ 1` below `1/2` and `≥ 1` above.
* `min(x, y) - J_t(x, y) ≤ arccos t/(2π)` (`SoS.MIS.min_sub_kernel_le`): `J_t(x, ·)` increases,
  and `x - J_t(x, x)` is largest at `x = 1/2`, where `J_t(1/2, 1/2) = 1/4 + arcsin t/(2π)`.
-/

@[expose] public section

namespace SoS

namespace MIS

open Set SoS.Gaussian.Borell

variable {t x y : ℝ}

/-! ### Concavity -/

theorem concaveOn_kernel_x (ht : t ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) fun x ↦ kernel t x y := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := Ico_subset_Ioo_left neg_one_lt_zero ht
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ kernelX t x y)
    (f'' := fun x ↦ kernelXX t x y) (convex_Ioo 0 1)
    (fun x hx ↦ (kernel_deriv_x ht' hx hy).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Ioo] at hx
  · exact (kernel_deriv_x ht' hx hy).hasDerivWithinAt
  · exact (kernelX_deriv_x hx).hasDerivWithinAt
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.1)
      (plackett_pos ht' _ _).le) (sq_nonneg _)

/-! ### Correlation -/

private theorem intervalIntegrable_plackett {u v : ℝ} (h : uIcc u v ⊆ Ioo (-1 : ℝ) 1)
    (z w : ℝ) : IntervalIntegrable (fun r ↦ plackett r z w) MeasureTheory.volume u v := by
  have hc : ContinuousOn (fun r : ℝ ↦ (r, z, w)) (uIcc u v) :=
    (continuous_id.prodMk (continuous_const (y := (z, w)))).continuousOn
  exact (plackett_continuousOn.comp hc fun r hr ↦ (h hr : r ∈ Ioo (-1 : ℝ) 1)).intervalIntegrable

private theorem plackett_le {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (z w : ℝ) :
    plackett r z w ≤ (2 * Real.pi)⁻¹ * (1 / sigma r) := by
  have hexp : Real.exp (-z ^ 2 / 2 + -conditionalArg r z w ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z, sq_nonneg (conditionalArg r z w)])
  unfold plackett
  rw [density_mul, density_zero_sq, mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp)
    (sigma_pos hr).le

theorem kernel_sub_kernel_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (x y : ℝ) :
    kernel v x y - kernel u x y ≤ (Real.arcsin v - Real.arcsin u) / (2 * Real.pi) := by
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ v → uIcc a b ⊆ Ioo (-1 : ℝ) 1 :=
    fun ha hab hb r hr ↦ by
      rw [uIcc_of_le hab] at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hs : uIcc u v ⊆ Ioo (-1 : ℝ) 1 := hsub hu huv le_rfl
  have hi : IntervalIntegrable (fun r ↦ 1 / sigma r) MeasureTheory.volume u v :=
    (continuousOn_const.div sigma_continuous.continuousOn
      fun r hr ↦ (sigma_pos (hs hr)).ne').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arcsin)
    (f' := fun r ↦ 1 / sigma r) (fun r hr ↦ Real.hasDerivAt_arcsin (hs hr).1.ne' (hs hr).2.ne) hi
  have hle := intervalIntegral.integral_mono_on huv (intervalIntegrable_plackett hs _ _)
    (hi.const_mul (2 * Real.pi)⁻¹) fun r hr ↦
      plackett_le (hs (by rwa [uIcc_of_le huv])) (quantile x) (quantile y)
  unfold kernel
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_plackett (hsub le_rfl (hu.trans huv) le_rfl) _ _)
    (intervalIntegrable_plackett (hsub le_rfl hu huv) _ _)]
  rw [intervalIntegral.integral_const_mul, hftc] at hle
  rwa [div_eq_inv_mul]

theorem kernel_le_mul_add (ht : t ∈ Ico (0 : ℝ) 1) (x y : ℝ) : kernel t x y ≤ x * y + 1 / 4 := by
  have h := kernel_sub_kernel_le le_rfl ht.1 ht.2 x y
  have h0 : kernel 0 x y = x * y := by simp [kernel]
  rw [h0, Real.arcsin_zero, sub_zero] at h
  have h4 : Real.arcsin t / (2 * Real.pi) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.arcsin_le_pi_div_two t]
  linarith

/-! ### Means -/

private theorem cdf_add_cdf_le {α β : ℝ} (h : α + β ≤ 0) : cdf α + cdf β ≤ 1 := by
  have h' := cdf_strictMono.monotone (show α ≤ -β by linarith)
  rw [cdf_neg] at h'
  linarith

private theorem one_le_cdf_add_cdf {α β : ℝ} (h : 0 ≤ α + β) : 1 ≤ cdf α + cdf β := by
  have h' := cdf_strictMono.monotone (show -β ≤ α by linarith)
  rw [cdf_neg] at h'
  linarith

private theorem conditionalArg_add (t z w : ℝ) :
    conditionalArg t z w + conditionalArg t w z = (1 - t) * (z + w) / sigma t := by
  unfold conditionalArg
  ring

private theorem quantile_nonpos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : p ≤ 1 / 2) :
    quantile p ≤ 0 := by
  rw [← quantile_half]
  exact quantile_strictMonoOn.monotoneOn hp ⟨by norm_num, by norm_num⟩ h

private theorem quantile_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : 1 / 2 ≤ p) :
    0 ≤ quantile p := by
  rw [← quantile_half]
  exact quantile_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ hp h

/-- Below `1/2`, `J_x + J_y ≤ 1`. -/
private theorem kernelX_add_le_one (ht : t ∈ Ico (0 : ℝ) 1) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp2 : p ≤ 1 / 2) (hq2 : q ≤ 1 / 2) :
    kernelX t p q + kernelX t q p ≤ 1 := by
  apply cdf_add_cdf_le
  rw [conditionalArg_add]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2])
    (by linarith [quantile_nonpos hp hp2, quantile_nonpos hq hq2])) (Real.sqrt_nonneg _)

/-- Above `1/2`, `J_x + J_y ≥ 1`. -/
private theorem one_le_kernelX_add (ht : t ∈ Ico (0 : ℝ) 1) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp2 : 1 / 2 ≤ p) (hq2 : 1 / 2 ≤ q) :
    1 ≤ kernelX t p q + kernelX t q p := by
  apply one_le_cdf_add_cdf
  rw [conditionalArg_add]
  exact div_nonneg (mul_nonneg (by linarith [ht.2])
    (by linarith [quantile_nonneg hp hp2, quantile_nonneg hq hq2])) (Real.sqrt_nonneg _)

private theorem path_mem {μ s : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    μ + s * (1 - 2 * μ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> nlinarith [hμ.1, hμ.2]

private theorem path_le_half {μ s : ℝ} (hs : s < 1 / 2) (h : μ ≤ 1 / 2) :
    μ + s * (1 - 2 * μ) ≤ 1 / 2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ 1 / 2 - μ by linarith)]

private theorem half_le_path {μ s : ℝ} (hs : s < 1 / 2) (h : 1 / 2 ≤ μ) :
    1 / 2 ≤ μ + s * (1 - 2 * μ) := by
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ μ - 1 / 2 by linarith)]

/-- Along the path towards `1/2`, the derivative of `J_t` is at most `1 - 2μ` for `μ ≤ ν`. -/
private theorem mean_shift_deriv_le (ht : t ∈ Ico (0 : ℝ) 1) {μ ν s : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) (hμν : μ ≤ ν) (hs0 : 0 ≤ s)
    (hs : s < 1 / 2) :
    kernelX t (μ + s * (1 - 2 * μ)) (ν + s * (1 - 2 * ν)) * (1 - 2 * μ) +
      kernelX t (ν + s * (1 - 2 * ν)) (μ + s * (1 - 2 * μ)) * (1 - 2 * ν) ≤ 1 - 2 * μ := by
  have hp := path_mem hμ hs0 hs
  have hq := path_mem hν hs0 hs
  have hJx : kernelX t (μ + s * (1 - 2 * μ)) (ν + s * (1 - 2 * ν)) ∈ Ioo (0 : ℝ) 1 :=
    cdf_mem_Ioo _
  have hJy : kernelX t (ν + s * (1 - 2 * ν)) (μ + s * (1 - 2 * μ)) ∈ Ioo (0 : ℝ) 1 :=
    cdf_mem_Ioo _
  rcases le_or_gt μ (1 / 2) with h1 | h1
  · rcases le_or_gt ν (1 / 2) with h2 | h2
    · have hsum := kernelX_add_le_one ht hp hq (path_le_half hs h1) (path_le_half hs h2)
      nlinarith [mul_nonneg hJy.1.le (sub_nonneg.2 hμν),
        mul_nonneg (sub_nonneg.2 hsum) (show 0 ≤ 1 - 2 * μ by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hJx.2.le) (show 0 ≤ 1 - 2 * μ by linarith),
        mul_nonneg hJy.1.le (show 0 ≤ 2 * ν - 1 by linarith)]
  · have hsum := one_le_kernelX_add ht hp hq (half_le_path hs h1.le)
      (half_le_path hs (by linarith))
    nlinarith [mul_nonneg hJy.1.le (sub_nonneg.2 hμν),
      mul_nonneg (sub_nonneg.2 hsum) (show 0 ≤ 2 * μ - 1 by linarith)]

private theorem kernel_mean_shift_of_le (ht : t ∈ Ico (0 : ℝ) 1) {a μ ν : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 1 / 2) (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) (hμν : μ ≤ ν) :
    kernel t (μ + a * (1 - 2 * μ)) (ν + a * (1 - 2 * ν)) - kernel t μ ν ≤ a * (1 - 2 * μ) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := Ico_subset_Ioo_left neg_one_lt_zero ht
  have hd : ∀ s ∈ Icc 0 a, HasDerivAt
      (fun s ↦ s * (1 - 2 * μ) - kernel t (μ + s * (1 - 2 * μ)) (ν + s * (1 - 2 * ν)))
      ((1 - 2 * μ) - (kernelX t (μ + s * (1 - 2 * μ)) (ν + s * (1 - 2 * ν)) * (1 - 2 * μ) +
        kernelX t (ν + s * (1 - 2 * ν)) (μ + s * (1 - 2 * μ)) * (1 - 2 * ν))) s :=
    fun s hs ↦ (hasDerivAt_mul_const _).sub (kernel_line_deriv ht'
      (path_mem hμ hs.1 (hs.2.trans_lt ha)) (path_mem hν hs.1 (hs.2.trans_lt ha)))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs
      linarith [mean_shift_deriv_le ht hμ hν hμν hs.1.le (hs.2.trans ha)]
  have h := hmono ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  simp only [zero_mul, add_zero, zero_sub] at h
  linarith

theorem kernel_mean_shift (ht : t ∈ Ico (0 : ℝ) 1) {a μ ν : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (hμ : μ ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) :
    kernel t (a + (1 - 2 * a) * μ) (a + (1 - 2 * a) * ν) - kernel t μ ν ≤
      a * (1 - 2 * min μ ν) := by
  have e : ∀ m : ℝ, a + (1 - 2 * a) * m = m + a * (1 - 2 * m) := fun m ↦ by ring
  rw [e, e]
  rcases le_total μ ν with h | h
  · rw [min_eq_left h]
    exact kernel_mean_shift_of_le ht ha0 ha hμ hν h
  · rw [min_eq_right h, kernel_symm t, kernel_symm t μ]
    exact kernel_mean_shift_of_le ht ha0 ha hν hμ h

/-! ### Distance from the minimum -/

private theorem kernel_monotoneOn_y (ht : t ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (kernel t x) (Ioo (0 : ℝ) 1) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := Ico_subset_Ioo_left neg_one_lt_zero ht
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y ↦ kernelX t y x) (convex_Ioo 0 1)
    (fun y hy ↦ (kernel_deriv_y ht' hx hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ ?_) fun y hy ↦ (cdf_mem_Ioo _).1.le
  rw [interior_Ioo] at hy ⊢
  exact (kernel_deriv_y ht' hx hy).hasDerivWithinAt

/-- `x - J_t(x, x)` is largest at `x = 1/2`. -/
private theorem sub_kernel_diag_le (ht : t ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x - kernel t x x ≤ Real.arccos t / (2 * Real.pi) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := Ico_subset_Ioo_left neg_one_lt_zero ht
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ s - kernel t s s)
      (1 - (kernelX t s s + kernelX t s s)) s := by
    intro s hs
    have h := kernel_line_deriv (x := 0) (y := 0) (a := 1) (b := 1) (u := s) ht'
      (by simpa using hs) (by simpa using hs)
    simp only [zero_add, mul_one] at h
    exact (hasDerivAt_id' s).sub h
  have hc : ContinuousOn (fun s ↦ s - kernel t s s) (Ioo (0 : ℝ) 1) :=
    fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hhalf : (1 / 2 : ℝ) - kernel t (1 / 2) (1 / 2) = Real.arccos t / (2 * Real.pi) := by
    rw [kernel_half ht', Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← hhalf]
  rcases le_total x (1 / 2) with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (1 / 2))
      (f' := fun s ↦ 1 - (kernelX t s s + kernelX t s s))
      (hc.mono fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      ⟨hx.1, h⟩ ⟨by norm_num, le_rfl⟩ h <;> rw [interior_Ioc] at hs
    · exact (hd s ⟨hs.1, by linarith [hs.2]⟩).hasDerivWithinAt
    · linarith [kernelX_add_le_one ht ⟨hs.1, by linarith [hs.2]⟩ ⟨hs.1, by linarith [hs.2]⟩
        hs.2.le hs.2.le]
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico (1 / 2) 1)
      (f' := fun s ↦ 1 - (kernelX t s s + kernelX t s s))
      (hc.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      ⟨le_rfl, by norm_num⟩ ⟨h, hx.2⟩ h <;> rw [interior_Ico] at hs
    · exact (hd s ⟨by linarith [hs.1], hs.2⟩).hasDerivWithinAt
    · linarith [one_le_kernelX_add ht ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith [hs.1], hs.2⟩
        hs.1.le hs.1.le]

theorem min_sub_kernel_le (ht : t ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : min x y - kernel t x y ≤ Real.arccos t / (2 * Real.pi) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith [kernel_monotoneOn_y ht hx hx hy h, sub_kernel_diag_le ht hx]
  · rw [min_eq_right h, kernel_symm t x y]
    linarith [kernel_monotoneOn_y ht hy hy hx h, sub_kernel_diag_le ht hy]

/-! ### Bernstein polynomials -/

/-- The tensor Bernstein polynomial of the grid values of `J_t` on `[a, 1 - a]²` lies below
`J_t`. -/
theorem tensor_le_kernel (ht : t ∈ Ico (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hN : 1 ≤ N) (hx : x ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) :
    tensor N N (fun k l ↦ kernel t (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l)) a
      (1 - 2 * a) x y ≤ kernel t x y := by
  have hbox : a + (1 - 2 * a) = 1 - a := by ring
  have hsub : Icc a (a + (1 - 2 * a)) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨by linarith [ha.1, hz.1], by linarith [ha.1, hz.2]⟩
  refine tensor_le_of_concaveOn (by linarith [ha.2]) hN
    (fun y hy ↦ (concaveOn_kernel_x ht (hsub hy)).subset hsub (convex_Icc _ _))
    (fun x hx ↦ ?_) (by rwa [hbox]) (by rwa [hbox])
  rw [show kernel t x = fun y ↦ kernel t y x from funext (kernel_symm t x)]
  exact (concaveOn_kernel_x ht (hsub hx)).subset hsub (convex_Icc _ _)

end MIS

end SoS
