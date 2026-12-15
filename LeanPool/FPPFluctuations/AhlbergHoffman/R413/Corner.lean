/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Convex.Smooth

/-!
# Transverse one-sided derivatives of a planar norm

Fix a seminorm `μ` on the plane and `b ∈ ℝ`, and put `u = (1, b)`. In the coordinates
`x(z) = z₁` and `r(z) = z₂ - b z₁` a vector is `z = x(z) u + r(z) e₂`. The section
`t ↦ μ (u + t e₂)` is convex; `aLeft μ b` and `aRight μ b` are its left and right derivatives at
`0` (`a₋` and `a₊`). For a slope `m` the functional
`suppFun μ b m z = μ(u) x(z) + m r(z)` is `f_±` when `m = a_±`.

* `suppFun_le`: if `aLeft ≤ m ≤ aRight` then `suppFun μ b m ≤ μ` (these are supporting
  functionals);
* `eventually_trSec_le_right`, `eventually_trSec_le_left`: the one-sided estimates;
* `sub_suppFun_le_of_slope`: the estimate in homogeneous form, for vectors in a thin one-sided cone;
* `differentiableAt_dirVec`: if the two transverse derivatives agree, `μ` is differentiable at
  `u` (via the uniqueness of the supporting functional);
* `differentiableAt_of_aLeft_eq_aRight`: if the transverse derivatives agree for every
  `|b| ≤ 1`, for `μ` and for `μ` composed with the coordinate swap, then `μ` is differentiable at
  every nonzero vector (the reduction by homogeneity and signed-coordinate permutations).
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.R413

open AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²}

/-! ### The direction `u = (1, b)` and the transverse section -/

/-- The direction `u = (1, b)`. -/
noncomputable def dirVec (b : ℝ) : ℝ² := !₂[1, b]

@[simp] theorem dirVec_apply_zero (b : ℝ) : dirVec b 0 = 1 := by simp [dirVec]

@[simp] theorem dirVec_apply_one (b : ℝ) : dirVec b 1 = b := by simp [dirVec]

theorem dirVec_ne_zero (b : ℝ) : dirVec b ≠ 0 := by
  intro h
  have := congrArg (fun v : ℝ² ↦ v 0) h
  simp at this

/-- Every vector is `x(q) u + r(q) e₂`, with `x(q) = q₀` and `r(q) = q₁ - b q₀`. -/
theorem decomp_dirVec (b : ℝ) (q : ℝ²) : q = q 0 • dirVec b + (q 1 - b * q 0) • e1 := by
  rw [eq_iff]
  simp
  ring

/-- The transverse section `t ↦ μ (u + t e₂)`. -/
noncomputable def trSec (μ : Seminorm ℝ ℝ²) (b t : ℝ) : ℝ := μ (dirVec b + t • e1)

theorem trSec_zero (μ : Seminorm ℝ ℝ²) (b : ℝ) : trSec μ b 0 = μ (dirVec b) := by
  simp [trSec]

theorem convexOn_trSec (μ : Seminorm ℝ ℝ²) (b : ℝ) : ConvexOn ℝ univ (trSec μ b) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  obtain rfl : t = 1 - s := by linarith
  have heq : dirVec b + (s * u + (1 - s) * v) • e1 =
      s • (dirVec b + u • e1) + (1 - s) • (dirVec b + v • e1) := by
    module
  simp only [trSec, smul_eq_mul]
  rw [heq]
  calc μ (s • (dirVec b + u • e1) + (1 - s) • (dirVec b + v • e1))
      ≤ μ (s • (dirVec b + u • e1)) + μ ((1 - s) • (dirVec b + v • e1)) := map_add_le_add _ _ _
    _ = s * μ (dirVec b + u • e1) + (1 - s) * μ (dirVec b + v • e1) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

/-- `a₋`: the left derivative at `0` of `t ↦ μ (u + t e₂)`. -/
noncomputable def aLeft (μ : Seminorm ℝ ℝ²) (b : ℝ) : ℝ := derivWithin (trSec μ b) (Iio 0) 0

/-- `a₊`: the right derivative at `0` of `t ↦ μ (u + t e₂)`. -/
noncomputable def aRight (μ : Seminorm ℝ ℝ²) (b : ℝ) : ℝ := derivWithin (trSec μ b) (Ioi 0) 0

theorem zero_mem_interior_univ : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp

theorem aLeft_le_aRight (μ : Seminorm ℝ ℝ²) (b : ℝ) : aLeft μ b ≤ aRight μ b :=
  (convexOn_trSec μ b).leftDeriv_le_rightDeriv_of_mem_interior zero_mem_interior_univ

/-- A slope between the one-sided derivatives is a subgradient of the section at `0`. -/
theorem subgrad_of_le {b m : ℝ} (hL : aLeft μ b ≤ m) (hR : m ≤ aRight μ b) (t : ℝ) :
    trSec μ b 0 + m * t ≤ trSec μ b t := by
  have hc := convexOn_trSec μ b
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := hc.slope_le_leftDeriv_of_mem_interior (mem_univ t) zero_mem_interior_univ ht
    rw [slope_def_field] at h
    have hsn : 0 < 0 - t := by linarith
    rw [div_le_iff₀ hsn] at h
    have := mul_le_mul_of_nonneg_right hL hsn.le
    simp only [aLeft] at this
    linarith
  · simp
  · have h := hc.rightDeriv_le_slope_of_mem_interior zero_mem_interior_univ (mem_univ t) ht
    rw [slope_def_field] at h
    rw [le_div_iff₀ (by linarith)] at h
    have := mul_le_mul_of_nonneg_right hR ht.le
    simp only [aRight] at this
    linarith

/-- A subgradient of the section at `0` lies between the one-sided derivatives. -/
theorem le_of_subgrad {b m : ℝ} (h : ∀ t : ℝ, trSec μ b 0 + m * t ≤ trSec μ b t) :
    aLeft μ b ≤ m ∧ m ≤ aRight μ b := by
  have hc := convexOn_trSec μ b
  constructor
  · rw [aLeft, hc.leftDeriv_eq_sSup_slope_of_mem_interior zero_mem_interior_univ]
    refine csSup_le ⟨_, -1, ⟨mem_univ _, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    rw [slope_def_field]
    simp only [sub_zero]
    rw [div_le_iff_of_neg hy]
    linarith [h y]
  · rw [aRight, hc.rightDeriv_eq_sInf_slope_of_mem_interior zero_mem_interior_univ]
    refine le_csInf ⟨_, 1, ⟨mem_univ _, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    rw [slope_def_field]
    simp only [sub_zero]
    rw [le_div_iff₀ hy]
    linarith [h y]

/-! ### The functionals `f_±` -/

/-- The functional `z ↦ μ(u) x(z) + m r(z)`; with `m = a_±` it is `f_±`. -/
noncomputable def suppFun (μ : Seminorm ℝ ℝ²) (b m : ℝ) : ℝ² →L[ℝ] ℝ :=
  (μ (dirVec b) - m * b) • (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ) +
    m • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)

theorem suppFun_apply (b m : ℝ) (q : ℝ²) :
    suppFun μ b m q = μ (dirVec b) * q 0 + m * (q 1 - b * q 0) := by
  simp only [suppFun, add_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

theorem suppFun_dirVec (b m : ℝ) : suppFun μ b m (dirVec b) = μ (dirVec b) := by
  rw [suppFun_apply]
  simp

theorem suppFun_e1 (b m : ℝ) : suppFun μ b m e1 = m := by
  rw [suppFun_apply]
  simp

/-- Homogeneity: for `q₀ > 0`, `μ q = q₀ μ (u + (r(q) / q₀) e₂)`. -/
theorem seminorm_eq_mul_trSec (b : ℝ) {q : ℝ²} (hq : 0 < q 0) :
    μ q = q 0 * trSec μ b ((q 1 - b * q 0) / q 0) := by
  have hq' : q = q 0 • (dirVec b + ((q 1 - b * q 0) / q 0) • e1) := by
    conv_lhs => rw [decomp_dirVec b q]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hq.ne']
  conv_lhs => rw [hq']
  rw [map_smul_eq_mul, Real.norm_of_nonneg hq.le, trSec]

/-- **Supporting functionals**: a slope between the one-sided derivatives gives a
functional below `μ`. -/
theorem suppFun_le {b m : ℝ} (hL : aLeft μ b ≤ m) (hR : m ≤ aRight μ b) (q : ℝ²) :
    suppFun μ b m q ≤ μ q := by
  have hsub := subgrad_of_le hL hR
  have hpos : ∀ q : ℝ², 0 < q 0 → suppFun μ b m q ≤ μ q := by
    intro q hq
    rw [seminorm_eq_mul_trSec b hq, suppFun_apply]
    have h1 := mul_le_mul_of_nonneg_left (hsub ((q 1 - b * q 0) / q 0)) hq.le
    rw [trSec_zero, mul_add] at h1
    have h2 : q 0 * (m * ((q 1 - b * q 0) / q 0)) = m * (q 1 - b * q 0) := by
      field_simp
    linarith
  rcases lt_or_ge 0 (q 0) with hq | hq
  · exact hpos q hq
  have hM : 0 < (q + (1 - q 0) • dirVec b) 0 := by simp
  have h1 := hpos _ hM
  rw [map_add, map_smul, smul_eq_mul, suppFun_dirVec] at h1
  have h2 : μ (q + (1 - q 0) • dirVec b) ≤ μ q + (1 - q 0) * μ (dirVec b) := by
    calc μ (q + (1 - q 0) • dirVec b) ≤ μ q + μ ((1 - q 0) • dirVec b) := map_add_le_add _ _ _
      _ = μ q + (1 - q 0) * μ (dirVec b) := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith)]
  linarith

theorem suppFun_aLeft_le (b : ℝ) (q : ℝ²) : suppFun μ b (aLeft μ b) q ≤ μ q :=
  suppFun_le le_rfl (aLeft_le_aRight μ b) q

theorem suppFun_aRight_le (b : ℝ) (q : ℝ²) : suppFun μ b (aRight μ b) q ≤ μ q :=
  suppFun_le (aLeft_le_aRight μ b) le_rfl q

/-! ### The one-sided estimates (4.2) -/

/-- (4.2) on the right: `μ (u + t e₂) ≤ μ(u) + (a₊ + ε) t` for small `t > 0`. -/
theorem eventually_trSec_le_right (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), trSec μ b t ≤ trSec μ b 0 + (aRight μ b + ε) * t := by
  have hd := (convexOn_trSec μ b).hasDerivWithinAt_rightDeriv_of_mem_interior
    zero_mem_interior_univ
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).1 hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (trSec μ b) 0 t < aRight μ b + ε :=
    ht (Iio_mem_nhds (by unfold aRight; linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2
  rw [mem_Ioi] at h2
  rw [slope_def_field, sub_zero, div_lt_iff₀ h2] at h1
  linarith

/-- (4.2) on the left: `μ (u + t e₂) ≤ μ(u) + (a₋ - ε) t` for small `t < 0`. -/
theorem eventually_trSec_le_left (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), trSec μ b t ≤ trSec μ b 0 + (aLeft μ b - ε) * t := by
  have hd := (convexOn_trSec μ b).hasDerivWithinAt_leftDeriv_of_mem_interior
    zero_mem_interior_univ
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio 0) (by simp)).1 hd
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), aLeft μ b - ε < slope (trSec μ b) 0 t :=
    ht (Ioi_mem_nhds (by unfold aLeft; linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2
  rw [mem_Iio] at h2
  rw [slope_def_field, sub_zero, lt_div_iff_of_neg h2] at h1
  linarith

/-- (4.2) in homogeneous form: for every `ε > 0` there is `δ > 0` such that
`μ q - f_σ q ≤ ε σ r(q)` whenever `q₀ > 0` and `0 < σ r(q) ≤ δ q₀`. Here `σ = +1` uses
`f₊ = suppFun μ b a₊` and `σ = -1` uses `f₋ = suppFun μ b a₋`. -/
theorem sub_suppFun_le_of_slope (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ℝ², 0 < q 0 →
      (0 < q 1 - b * q 0 → q 1 - b * q 0 ≤ δ * q 0 →
        μ q - suppFun μ b (aRight μ b) q ≤ ε * (q 1 - b * q 0)) ∧
      (q 1 - b * q 0 < 0 → -(q 1 - b * q 0) ≤ δ * q 0 →
        μ q - suppFun μ b (aLeft μ b) q ≤ ε * (-(q 1 - b * q 0))) := by
  obtain ⟨δ₁, hδ₁, hR⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (eventually_trSec_le_right (μ := μ) b hε)
  obtain ⟨δ₂, hδ₂, hL⟩ :=
    (nhdsLT_basis (0 : ℝ)).eventually_iff.1 (eventually_trSec_le_left (μ := μ) b hε)
  simp only [mem_Ioo] at hR hL
  have hδ : 0 < min δ₁ (-δ₂) := lt_min hδ₁ (by linarith)
  refine ⟨min δ₁ (-δ₂) / 2, by positivity, fun q hq ↦ ⟨fun hr hrδ ↦ ?_, fun hr hrδ ↦ ?_⟩⟩
  · set t := (q 1 - b * q 0) / q 0 with htdef
    have htpos : 0 < t := div_pos hr hq
    have htδ : t < δ₁ := by
      rw [htdef, div_lt_iff₀ hq]
      have : min δ₁ (-δ₂) / 2 < δ₁ := by
        have := min_le_left δ₁ (-δ₂); linarith
      nlinarith
    have h := hR ⟨htpos, htδ⟩
    rw [seminorm_eq_mul_trSec b hq, suppFun_apply, ← trSec_zero, ← htdef]
    have h1 := mul_le_mul_of_nonneg_left h hq.le
    have h2 : q 0 * t = q 1 - b * q 0 := by rw [htdef]; field_simp
    have h3 : q 0 * ((aRight μ b + ε) * t) = (aRight μ b + ε) * (q 1 - b * q 0) := by
      rw [← h2]; ring
    rw [mul_add, h3] at h1
    linarith
  · set t := (q 1 - b * q 0) / q 0 with htdef
    have htneg : t < 0 := div_neg_of_neg_of_pos hr hq
    have htδ : δ₂ < t := by
      have h3 : -t < -δ₂ := by
        have h4 : -t = -(q 1 - b * q 0) / q 0 := by rw [htdef, neg_div]
        rw [h4, div_lt_iff₀ hq]
        have : min δ₁ (-δ₂) / 2 < -δ₂ := by
          have := min_le_right δ₁ (-δ₂); linarith
        nlinarith
      linarith
    have h := hL ⟨htδ, htneg⟩
    rw [seminorm_eq_mul_trSec b hq, suppFun_apply, ← trSec_zero, ← htdef]
    have h1 := mul_le_mul_of_nonneg_left h hq.le
    have h2 : q 0 * t = q 1 - b * q 0 := by rw [htdef]; field_simp
    have h3 : q 0 * ((aLeft μ b - ε) * t) = (aLeft μ b - ε) * (q 1 - b * q 0) := by
      rw [← h2]; ring
    rw [mul_add, h3] at h1
    linarith

/-! ### Section 9: from equal transverse derivatives to differentiability -/

/-- A functional supporting `μ` at `u` is `suppFun μ b m` for a subgradient slope `m`. -/
theorem eq_suppFun_of_isSupportAt (hμ : ∀ x, μ x = 0 → x = 0) {b : ℝ} {ρ : ℝ² →L[ℝ] ℝ}
    (hρ : IsSupportAt μ ρ (dirVec b)) :
    ρ = suppFun μ b (ρ e1) ∧ aLeft μ b ≤ ρ e1 ∧ ρ e1 ≤ aRight μ b := by
  refine ⟨?_, le_of_subgrad fun t ↦ ?_⟩
  · ext q
    conv_lhs => rw [decomp_dirVec b q]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hρ.2, suppFun_apply]
    ring
  · have := hρ.le hμ (dirVec b + t • e1)
    rw [map_add, map_smul, smul_eq_mul, hρ.2] at this
    rw [trSec_zero, trSec]
    linarith

/-- **Differentiability from equal transverse derivatives.** If the two transverse derivatives
agree, the supporting
functional at `u = (1, b)` is unique, so `μ` is differentiable at `u`. -/
theorem differentiableAt_dirVec (hμ : ∀ x, μ x = 0 → x = 0) {b : ℝ}
    (h : aLeft μ b = aRight μ b) : DifferentiableAt ℝ μ (dirVec b) := by
  rw [← existsUnique_isSupportAt_iff_differentiableAt hμ (dirVec_ne_zero b)]
  obtain ⟨ρ, hρ⟩ := exists_isSupportAt hμ (dirVec_ne_zero b)
  have key : ∀ σ, IsSupportAt μ σ (dirVec b) → σ = suppFun μ b (aRight μ b) := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := eq_suppFun_of_isSupportAt hμ hσ
    rw [h1, le_antisymm h3 (h ▸ h2)]
  exact ⟨ρ, hρ, fun σ hσ ↦ (key σ hσ).trans (key ρ hρ).symm⟩

/-- Differentiability is invariant under positive dilations. -/
theorem differentiableAt_smul_of_pos {x : ℝ²} {c : ℝ} (hc : 0 < c)
    (h : DifferentiableAt ℝ μ x) : DifferentiableAt ℝ μ (c • x) := by
  have heq : (μ : ℝ² → ℝ) = fun y ↦ c * μ (c⁻¹ • y) := by
    funext y
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  rw [heq]
  have hx : c⁻¹ • c • x = x := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hlin : DifferentiableAt ℝ (fun y : ℝ² ↦ c⁻¹ • y) (c • x) :=
    (differentiableAt_id).const_smul c⁻¹
  have hμ' : DifferentiableAt ℝ μ (c⁻¹ • c • x) := by rw [hx]; exact h
  exact (hμ'.comp (c • x) hlin).const_mul c

/-- Differentiability is invariant under `x ↦ -x`. -/
theorem differentiableAt_neg {x : ℝ²} (h : DifferentiableAt ℝ μ x) :
    DifferentiableAt ℝ μ (-x) := by
  have heq : (μ : ℝ² → ℝ) = fun y ↦ μ (-y) := by
    funext y
    rw [map_neg_eq_map]
  rw [heq]
  have h' : DifferentiableAt ℝ μ (-(-x)) := by rw [neg_neg]; exact h
  exact h'.comp (-x) differentiableAt_id.neg

/-- The coordinate swap `(x₀, x₁) ↦ (x₁, x₀)`. -/
noncomputable def swapL : ℝ² →L[ℝ] ℝ² :=
  (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight e0 +
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight e1

@[simp] theorem swapL_apply_zero (x : ℝ²) : swapL x 0 = x 1 := by simp [swapL]

@[simp] theorem swapL_apply_one (x : ℝ²) : swapL x 1 = x 0 := by simp [swapL]

@[simp] theorem swapL_swapL (x : ℝ²) : swapL (swapL x) = x := by
  rw [eq_iff]; simp

/-- `μ` composed with the coordinate swap. -/
noncomputable def swapSeminorm (μ : Seminorm ℝ ℝ²) : Seminorm ℝ ℝ² :=
  μ.comp swapL.toLinearMap

@[simp] theorem swapSeminorm_apply (μ : Seminorm ℝ ℝ²) (x : ℝ²) :
    swapSeminorm μ x = μ (swapL x) := rfl

theorem swapSeminorm_definite (hμ : ∀ x, μ x = 0 → x = 0) (x : ℝ²)
    (hx : swapSeminorm μ x = 0) : x = 0 := by
  have := hμ _ hx
  rw [← swapL_swapL x]
  exact (congrArg swapL this).trans (map_zero swapL)

/-- Equal transverse derivatives for every `|b| ≤ 1` give differentiability on the double cone
`|x₁| ≤ |x₀|`. -/
theorem differentiableAt_of_abs_le (hμ : ∀ x, μ x = 0 → x = 0)
    (h : ∀ b : ℝ, |b| ≤ 1 → aLeft μ b = aRight μ b) {x : ℝ²} (hx : x ≠ 0)
    (hle : |x 1| ≤ |x 0|) : DifferentiableAt ℝ μ x := by
  have h0 : x 0 ≠ 0 := by
    intro h0
    apply hx
    rw [h0, abs_zero] at hle
    rw [eq_iff]
    exact ⟨h0, by simpa using abs_nonpos_iff.1 hle⟩
  have hb : |x 1 / x 0| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 h0)]
    exact hle
  have hd := differentiableAt_dirVec hμ (h _ hb)
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hx' : (-x 0) • dirVec (x 1 / x 0) = -x := by
      rw [eq_iff]; simp; field_simp
    have := differentiableAt_smul_of_pos (neg_pos.2 hneg) hd
    rw [hx'] at this
    simpa using differentiableAt_neg this
  · have hx' : x 0 • dirVec (x 1 / x 0) = x := by
      rw [eq_iff]; simp; field_simp
    have := differentiableAt_smul_of_pos hpos hd
    rwa [hx'] at this

/-- **Reduction to the directions `(1, b)`, `|b| ≤ 1`.** If the two transverse
derivatives agree for every `|b| ≤ 1`, both for `μ` and for `μ` composed with the coordinate swap,
then `μ` is differentiable at every nonzero vector. -/
theorem differentiableAt_of_aLeft_eq_aRight (hμ : ∀ x, μ x = 0 → x = 0)
    (h₁ : ∀ b : ℝ, |b| ≤ 1 → aLeft μ b = aRight μ b)
    (h₂ : ∀ b : ℝ, |b| ≤ 1 → aLeft (swapSeminorm μ) b = aRight (swapSeminorm μ) b)
    {x : ℝ²} (hx : x ≠ 0) : DifferentiableAt ℝ μ x := by
  rcases le_or_gt |x 1| |x 0| with hle | hlt
  · exact differentiableAt_of_abs_le hμ h₁ hx hle
  · have hy : swapL x ≠ 0 := by
      intro h; apply hx; rw [← swapL_swapL x, h, map_zero]
    have hd := differentiableAt_of_abs_le (swapSeminorm_definite hμ) h₂ hy
      (by simpa using hlt.le)
    have heq : (μ : ℝ² → ℝ) = fun y ↦ swapSeminorm μ (swapL y) := by
      funext y
      simp
    rw [heq]
    exact hd.comp x swapL.differentiableAt

end AhlbergHoffman.R413
