/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Unique supporting functionals and differentiability

Let `μ` be a norm on the plane and `x ≠ 0`. With `J` the quarter turn, the function
`φ s = μ (x + s J x)` is convex on `ℝ`; for `b` between its left and right derivatives at `0`, the
functional `ρ_b` with `ρ_b x = μ x` and `ρ_b (J x) = b` is a supporting functional at `x`, and
every supporting functional at `x` is of this form. Hence:

* `exists_isSupportAt`: there is a supporting functional at every `x ≠ 0`;
* `existsUnique_isSupportAt_iff_differentiableAt`: the supporting functional at `x ≠ 0` is unique
  if and only if `μ` is (Fréchet) differentiable at `x`; then it is `fderiv ℝ μ x`;
* `isTangent_of_isSupporting`: if `μ` is differentiable off `0`, every supporting functional is
  tangent;
* `tendsto_of_isSupportAt`, `continuousOn_fderiv`: supporting functionals depend continuously on
  the point where the support is unique;
* `disjoint_contactArc`: if `μ` is differentiable off `0`, distinct supporting functionals have
  disjoint contact arcs.
-/

public section

open Set Filter Topology Metric Asymptotics

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ σ : ℝ² →L[ℝ] ℝ}

/-- `ρ` is the unique supporting functional of the unit ball of `μ` at some boundary point. -/
def IsTangent (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 2), μ p = 1 ∧ ρ p = 1 ∧
    (∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → ρ q ≤ 1) ∧
    ∀ σ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      (σ p = 1 ∧ ∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → σ q ≤ 1) → σ = ρ

/-! ### The quarter turn -/

/-- The rotation by a quarter turn, `(x₀, x₁) ↦ (-x₁, x₀)`. -/
noncomputable def rot : ℝ² →L[ℝ] ℝ² :=
  (-(EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ)).smulRight e0 +
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight e1

@[simp]
theorem rot_apply_zero (x : ℝ²) : rot x 0 = -x 1 := by
  simp [rot]

@[simp]
theorem rot_apply_one (x : ℝ²) : rot x 1 = x 0 := by
  simp [rot]

theorem inner_self_rot (x : ℝ²) : inner ℝ x (rot x) = 0 := by
  rw [inner_eq, rot_apply_zero, rot_apply_one]
  ring

theorem inner_rot_self (x : ℝ²) : inner ℝ (rot x) x = 0 := by
  rw [inner_eq, rot_apply_zero, rot_apply_one]
  ring

theorem inner_rot_rot (x : ℝ²) : inner ℝ (rot x) (rot x) = ‖x‖ ^ 2 := by
  rw [inner_eq, rot_apply_zero, rot_apply_one, norm_sq_eq]
  ring

theorem inner_self_eq (x : ℝ²) : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

/-- Decomposition of `q` in the orthogonal frame `x, J x`. -/
theorem expand {x : ℝ²} (hx : x ≠ 0) (q : ℝ²) :
    q = (inner ℝ x q / ‖x‖ ^ 2) • x + (inner ℝ (rot x) q / ‖x‖ ^ 2) • rot x := by
  have hn : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [eq_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, rot_apply_zero,
    rot_apply_one, norm_sq_eq]
  constructor <;> field_simp <;> ring

/-! ### The one-dimensional section -/

theorem convexOn_section (μ : Seminorm ℝ ℝ²) (x : ℝ²) :
    ConvexOn ℝ univ fun s : ℝ ↦ μ (x + s • rot x) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  obtain rfl : t = 1 - s := by linarith
  have heq : x + (s * u + (1 - s) * v) • rot x =
      s • (x + u • rot x) + (1 - s) • (x + v • rot x) := by
    module
  simp only [smul_eq_mul]
  rw [heq]
  calc μ (s • (x + u • rot x) + (1 - s) • (x + v • rot x))
      ≤ μ (s • (x + u • rot x)) + μ ((1 - s) • (x + v • rot x)) := map_add_le_add _ _ _
    _ = s * μ (x + u • rot x) + (1 - s) * μ (x + v • rot x) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

/-- The candidate supporting functional at `x` with slope `b` in the direction `J x`. -/
noncomputable def supp (μ : Seminorm ℝ ℝ²) (x : ℝ²) (b : ℝ) : ℝ² →L[ℝ] ℝ :=
  (μ x / ‖x‖ ^ 2) • innerSL ℝ x + (b / ‖x‖ ^ 2) • innerSL ℝ (rot x)

theorem supp_apply (x : ℝ²) (b : ℝ) (q : ℝ²) :
    supp μ x b q = μ x * (inner ℝ x q / ‖x‖ ^ 2) + b * (inner ℝ (rot x) q / ‖x‖ ^ 2) := by
  simp only [supp, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem supp_apply_self {x : ℝ²} (hx : x ≠ 0) (b : ℝ) : supp μ x b x = μ x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [supp_apply, inner_self_eq, inner_rot_self, div_self hn, zero_div]
  ring

theorem supp_apply_rot {x : ℝ²} (hx : x ≠ 0) (b : ℝ) : supp μ x b (rot x) = b := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [supp_apply, inner_self_rot, inner_rot_rot, div_self hn, zero_div]
  ring

/-- A functional with `ρ x = μ x` is determined by its value on `J x`. -/
theorem eq_supp {x : ℝ²} (hx : x ≠ 0) (h : ρ x = μ x) : ρ = supp μ x (ρ (rot x)) := by
  ext q
  conv_lhs => rw [expand hx q]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h, supp_apply]
  ring

/-- Values of the section at nonzero multiples. -/
theorem seminorm_eq_mul_section {x : ℝ²} (hx : x ≠ 0) (q : ℝ²)
    (hα : 0 < inner ℝ x q / ‖x‖ ^ 2) :
    μ q = inner ℝ x q / ‖x‖ ^ 2 *
      μ (x + (inner ℝ (rot x) q / ‖x‖ ^ 2 / (inner ℝ x q / ‖x‖ ^ 2)) • rot x) := by
  conv_lhs => rw [expand hx q]
  rw [← Real.norm_of_nonneg hα.le, ← map_smul_eq_mul, Real.norm_of_nonneg hα.le, smul_add,
    smul_smul, mul_div_cancel₀ _ hα.ne']

/-- The subgradient inequality gives a functional below `μ`. -/
theorem supp_le_of_subgrad {x : ℝ²} (hx : x ≠ 0) {b : ℝ}
    (h : ∀ s : ℝ, μ x + b * s ≤ μ (x + s • rot x)) (q : ℝ²) : supp μ x b q ≤ μ q := by
  have hpos : ∀ q : ℝ², 0 < inner ℝ x q / ‖x‖ ^ 2 → supp μ x b q ≤ μ q := by
    intro q hα
    rw [seminorm_eq_mul_section hx q hα, supp_apply]
    have := h (inner ℝ (rot x) q / ‖x‖ ^ 2 / (inner ℝ x q / ‖x‖ ^ 2))
    have hmul := mul_le_mul_of_nonneg_left this hα.le
    have key : inner ℝ x q / ‖x‖ ^ 2 * (b * (inner ℝ (rot x) q / ‖x‖ ^ 2 /
        (inner ℝ x q / ‖x‖ ^ 2))) = b * (inner ℝ (rot x) q / ‖x‖ ^ 2) := by
      have hi : inner ℝ x q ≠ 0 := by
        intro h
        rw [h, zero_div] at hα
        exact lt_irrefl 0 hα
      field_simp
    rw [mul_add, key] at hmul
    linarith
  set α := inner ℝ x q / ‖x‖ ^ 2 with hαdef
  rcases lt_or_ge 0 α with hα | hα
  · exact hpos q hα
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hM : 0 < inner ℝ x (q + (1 - α) • x) / ‖x‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, inner_self_eq, add_div, mul_div_assoc, div_self hn,
      ← hαdef]
    linarith
  have h1 := hpos _ hM
  rw [map_add, map_smul, smul_eq_mul, supp_apply_self hx] at h1
  have h2 : μ (q + (1 - α) • x) ≤ μ q + (1 - α) * μ x := by
    calc μ (q + (1 - α) • x) ≤ μ q + μ ((1 - α) • x) := map_add_le_add _ _ _
      _ = μ q + (1 - α) * μ x := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith)]
  linarith

/-! ### One-sided derivatives of the section -/

theorem subgrad_of_le {x : ℝ²} {b : ℝ}
    (hL : derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Iio 0) 0 ≤ b)
    (hR : b ≤ derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Ioi 0) 0) (s : ℝ) :
    μ x + b * s ≤ μ (x + s • rot x) := by
  have hc := convexOn_section μ x
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h := hc.slope_le_leftDeriv_of_mem_interior (mem_univ s) h0 hs
    rw [slope_def_field] at h
    simp only [zero_smul, add_zero] at h
    have hsn : 0 < 0 - s := by linarith
    rw [div_le_iff₀ hsn] at h
    have := mul_le_mul_of_nonneg_right hL hsn.le
    linarith
  · simp
  · have h := hc.rightDeriv_le_slope_of_mem_interior h0 (mem_univ s) hs
    rw [slope_def_field] at h
    simp only [zero_smul, add_zero] at h
    rw [le_div_iff₀ (by linarith)] at h
    have := mul_le_mul_of_nonneg_right hR hs.le
    linarith

theorem le_of_subgrad {x : ℝ²} {b : ℝ} (h : ∀ s : ℝ, μ x + b * s ≤ μ (x + s • rot x)) :
    derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Iio 0) 0 ≤ b ∧
      b ≤ derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Ioi 0) 0 := by
  have hc := convexOn_section μ x
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  constructor
  · rw [hc.leftDeriv_eq_sSup_slope_of_mem_interior h0]
    refine csSup_le ⟨_, -1, ⟨mem_univ _, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    rw [div_le_iff_of_neg hy]
    linarith [h y]
  · rw [hc.rightDeriv_eq_sInf_slope_of_mem_interior h0]
    refine le_csInf ⟨_, 1, ⟨mem_univ _, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    rw [le_div_iff₀ hy]
    linarith [h y]

theorem subgrad_of_isSupportAt (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (h : IsSupportAt μ ρ x)
    (s : ℝ) : μ x + ρ (rot x) * s ≤ μ (x + s • rot x) := by
  have := h.le hμ (x + s • rot x)
  rw [map_add, map_smul, smul_eq_mul, h.2] at this
  linarith

theorem isSupportAt_supp (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hx : x ≠ 0) {b : ℝ}
    (h : ∀ s : ℝ, μ x + b * s ≤ μ (x + s • rot x)) : IsSupportAt μ (supp μ x b) x :=
  (isSupportAt_iff hμ).2 ⟨supp_le_of_subgrad hx h, supp_apply_self hx b⟩

/-- Every nonzero point carries a supporting functional. -/
theorem exists_isSupportAt (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hx : x ≠ 0) :
    ∃ ρ, IsSupportAt μ ρ x :=
  ⟨_, isSupportAt_supp hμ hx (subgrad_of_le
    ((convexOn_section μ x).leftDeriv_le_rightDeriv_of_mem_interior (by simp)) le_rfl)⟩

/-- At a point of differentiability, every supporting functional is the derivative. -/
theorem IsSupportAt.eq_fderiv (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (h : IsSupportAt μ ρ x)
    (hd : DifferentiableAt ℝ μ x) : ρ = fderiv ℝ μ x := by
  have hmin : IsLocalMin (fun q ↦ μ q - ρ q) x := Filter.Eventually.of_forall fun q ↦ by
    have h1 := h.le hμ q
    have h2 := h.2
    simp only
    linarith
  have h0 := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub hd ρ.differentiableAt, ρ.fderiv, sub_eq_zero] at h0
  exact h0.symm

theorem hasDerivAt_section {x : ℝ²}
    (h : derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Iio 0) 0 =
      derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Ioi 0) 0) :
    HasDerivAt (fun s : ℝ ↦ μ (x + s • rot x))
      (derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Ioi 0) 0) 0 := by
  have hc := convexOn_section μ x
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  have hR := hc.hasDerivWithinAt_rightDeriv_of_mem_interior h0
  have hL := hc.hasDerivWithinAt_leftDeriv_of_mem_interior h0
  rw [h] at hL
  have hU := hL.union hR
  rw [Iio_union_Ioi, compl_eq_univ_sdiff, hasDerivWithinAt_sdiff_singleton,
    hasDerivWithinAt_univ] at hU
  exact hU

/-- Differentiability of the section at `0` gives Fréchet differentiability of `μ` at `x`. -/
theorem hasFDerivAt_of_hasDerivAt_section {x : ℝ²} (hx : x ≠ 0) {a : ℝ}
    (ha : HasDerivAt (fun s : ℝ ↦ μ (x + s • rot x)) a 0) : HasFDerivAt μ (supp μ x a) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hr := hasDerivAt_iff_isLittleO_nhds_zero.1 ha
  simp only [zero_add, zero_smul, add_zero] at hr
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  have hαc : Continuous fun h : ℝ² ↦ inner ℝ x h / ‖x‖ ^ 2 :=
    (continuous_const.inner continuous_id).div_const _
  have hβc : Continuous fun h : ℝ² ↦ inner ℝ (rot x) h / ‖x‖ ^ 2 :=
    (continuous_const.inner continuous_id).div_const _
  have hcA : Continuous fun h : ℝ² ↦ 1 + inner ℝ x h / ‖x‖ ^ 2 := continuous_const.add hαc
  have hA : Tendsto (fun h : ℝ² ↦ 1 + inner ℝ x h / ‖x‖ ^ 2) (𝓝 0) (𝓝 1) := by
    simpa using hcA.tendsto 0
  have hs : Tendsto (fun h : ℝ² ↦ inner ℝ (rot x) h / ‖x‖ ^ 2 / (1 + inner ℝ x h / ‖x‖ ^ 2))
      (𝓝 0) (𝓝 0) := by
    have h' : Tendsto (fun h : ℝ² ↦ inner ℝ (rot x) h / ‖x‖ ^ 2 / (1 + inner ℝ x h / ‖x‖ ^ 2))
        (𝓝 0) (𝓝 (inner ℝ (rot x) 0 / ‖x‖ ^ 2 / 1)) := (hβc.tendsto 0).div hA one_ne_zero
    simpa using h'
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ²), (1 : ℝ) / 2 < 1 + inner ℝ x h / ‖x‖ ^ 2 :=
    hA.eventually (lt_mem_nhds (by norm_num))
  have h1 := hr.comp_tendsto hs
  have h2 : (fun h : ℝ² ↦ inner ℝ (rot x) h / ‖x‖ ^ 2 / (1 + inner ℝ x h / ‖x‖ ^ 2)) =O[𝓝 0]
      fun h ↦ h := by
    refine IsBigO.of_bound (2 * (‖rot x‖ / ‖x‖ ^ 2)) ?_
    filter_upwards [hev] with h hh
    have hApos : (0 : ℝ) < 1 + inner ℝ x h / ‖x‖ ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
    have hβ : |inner ℝ (rot x) h / ‖x‖ ^ 2| ≤ ‖rot x‖ / ‖x‖ ^ 2 * ‖h‖ := by
      rw [abs_div, abs_of_pos hn, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
      exact abs_real_inner_le_norm _ _
    have hK : 0 ≤ ‖rot x‖ / ‖x‖ ^ 2 * ‖h‖ := by positivity
    nlinarith
  have h3 := (hA.isBigO_one ℝ).smul_isLittleO (h1.trans_isBigO h2)
  refine h3.congr' ?_ (Eventually.of_forall fun h ↦ one_smul ℝ h)
  filter_upwards [hev] with h hh
  have hApos : (0 : ℝ) < 1 + inner ℝ x h / ‖x‖ ^ 2 := by linarith
  set A := 1 + inner ℝ x h / ‖x‖ ^ 2 with hAdef
  set t := inner ℝ (rot x) h / ‖x‖ ^ 2 / A with htdef
  have hAt : A * t = inner ℝ (rot x) h / ‖x‖ ^ 2 := mul_div_cancel₀ _ hApos.ne'
  have hxh : x + h = A • (x + t • rot x) := by
    conv_lhs => rw [expand hx h]
    rw [smul_add, smul_smul, hAt, hAdef]
    module
  simp only [Function.comp_apply]
  rw [hxh, map_smul_eq_mul, Real.norm_of_nonneg hApos.le, supp_apply, smul_eq_mul, smul_eq_mul]
  linear_combination (-a) * hAt

/-! ### Uniqueness and differentiability -/

/-- **Unique support and differentiability.** At `x ≠ 0` the supporting functional is unique if
and only if `μ` is differentiable at `x`. -/
theorem existsUnique_isSupportAt_iff_differentiableAt (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²}
    (hx : x ≠ 0) : (∃! ρ, IsSupportAt μ ρ x) ↔ DifferentiableAt ℝ μ x := by
  have hc := convexOn_section μ x
  have h0 : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  have hLR := hc.leftDeriv_le_rightDeriv_of_mem_interior h0
  constructor
  · rintro ⟨ρ, -, huniq⟩
    have hLeqR : derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Iio 0) 0 =
        derivWithin (fun s : ℝ ↦ μ (x + s • rot x)) (Ioi 0) 0 := by
      by_contra hne
      have h1 := huniq _ (isSupportAt_supp hμ hx (subgrad_of_le le_rfl hLR))
      have h2 := huniq _ (isSupportAt_supp hμ hx (subgrad_of_le hLR le_rfl))
      have := congrArg (fun τ : ℝ² →L[ℝ] ℝ ↦ τ (rot x)) (h1.trans h2.symm)
      simp only [supp_apply_rot hx] at this
      exact hne this
    exact (hasFDerivAt_of_hasDerivAt_section hx (hasDerivAt_section hLeqR)).differentiableAt
  · intro hd
    obtain ⟨ρ, hρ⟩ := exists_isSupportAt hμ hx
    exact ⟨ρ, hρ, fun σ hσ ↦ (hσ.eq_fderiv hμ hd).trans (hρ.eq_fderiv hμ hd).symm⟩

/-- At a point of differentiability, the derivative is the supporting functional. -/
theorem isSupportAt_fderiv (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ μ x) : IsSupportAt μ (fderiv ℝ μ x) x := by
  obtain ⟨ρ, hρ⟩ := exists_isSupportAt hμ hx
  rwa [← hρ.eq_fderiv hμ hd]

/-- If `μ` is differentiable off `0`, every supporting functional is tangent. -/
theorem isTangent_of_isSupporting (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (hρ : IsSupporting μ ρ) : IsTangent μ ρ := by
  obtain ⟨p, hp1, hρp, hle⟩ := hρ
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hρs : IsSupportAt μ ρ p := ⟨hle, by rw [hρp, hp1]⟩
  refine ⟨p, hp1, hρp, hle, fun σ hσ ↦ ?_⟩
  have hσs : IsSupportAt μ σ p := ⟨hσ.2, by rw [hσ.1, hp1]⟩
  rw [hσs.eq_fderiv hμ (hd p hp0), hρs.eq_fderiv hμ (hd p hp0)]

/-- **Continuity of supports.** Supporting functionals at points `xs n → x` converge to the
derivative at `x` when `μ` is differentiable at `x`. -/
theorem tendsto_of_isSupportAt (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²}
    (hd : DifferentiableAt ℝ μ x) {xs : ℕ → ℝ²} {ρs : ℕ → ℝ² →L[ℝ] ℝ}
    (hxs : Tendsto xs atTop (𝓝 x)) (hρs : ∀ n, IsSupportAt μ (ρs n) (xs n)) :
    Tendsto ρs atTop (𝓝 (fderiv ℝ μ x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm μ
  have hbd : ∀ n, ρs n ∈ closedBall (0 : ℝ² →L[ℝ] ℝ) C := fun n ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_of_le (fun q ↦ (hρs n).le hμ q) hC0 hC
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨τ, -, ψ, hψ, hτ⟩ := tendsto_subseq_of_bounded isBounded_closedBall
    (fun k ↦ hbd (ns k))
  refine ⟨ψ, ?_⟩
  have hxs' : Tendsto (fun k ↦ xs (ns (ψ k))) atTop (𝓝 x) :=
    hxs.comp (hns.comp hψ.tendsto_atTop)
  have hsupp : IsSupportAt μ τ x := by
    rw [isSupportAt_iff hμ]
    refine ⟨fun q ↦ ?_, ?_⟩
    · exact le_of_tendsto' (tendsto_apply_apply hτ tendsto_const_nhds)
        fun k ↦ (hρs (ns (ψ k))).le hμ q
    · have h1 := tendsto_apply_apply hτ hxs'
      have h2 : Tendsto (fun k ↦ μ (xs (ns (ψ k)))) atTop (𝓝 (μ x)) :=
        ((continuous_seminorm μ).tendsto x).comp hxs'
      exact tendsto_nhds_unique h1 (h2.congr fun k ↦ ((hρs (ns (ψ k))).2).symm)
  rw [← hsupp.eq_fderiv hμ hd]
  exact hτ

/-- If `μ` is differentiable off `0`, its derivative is continuous off `0`. -/
theorem continuousOn_fderiv (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) : ContinuousOn (fderiv ℝ μ) {x | x ≠ 0} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro xs hxs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs.eventually (eventually_ne_nhds hx))
  rw [← tendsto_add_atTop_iff_nat N]
  exact tendsto_of_isSupportAt hμ (hd x hx) ((tendsto_add_atTop_iff_nat N).2 hxs)
    fun n ↦ isSupportAt_fderiv hμ (hN (n + N) (by omega)) (hd _ (hN _ (by omega)))

/-- If `μ` is differentiable off `0`, distinct supporting functionals have disjoint contact
arcs. -/
theorem disjoint_contactArc (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (hne : ρ ≠ σ) : Disjoint (contactArc μ ρ) (contactArc μ σ) := by
  rw [Set.disjoint_left]
  intro u hu hu'
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [contactArc] at hu
  exact hne (((isSupportAt_of_mem_contactArc hρ hu).eq_fderiv hμ (hd u hu0)).trans
    ((isSupportAt_of_mem_contactArc hσ hu').eq_fderiv hμ (hd u hu0)).symm)

end AhlbergHoffman.Convex
