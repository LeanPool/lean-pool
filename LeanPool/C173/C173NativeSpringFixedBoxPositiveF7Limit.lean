/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringWholeBoxLocalization
public import LeanPool.C173.C173NativeSpringAdjustedChartDisplacement
public import LeanPool.C173.C173NativeSpringPositiveScalarF7Secant
public import LeanPool.C173.C173NativeProfileFixedBoxLimitJoin
public import LeanPool.C173.C173NativeProfileUniformInverse
import Mathlib.Tactic.Linarith

/-! # Fixed-box native profile from the strict measured F7 anchor -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ContDiff
namespace C173.SpringBridge
open C173.Call47

/-- One local choice covers every smaller fixed physical search box.
The exact original infimum is over all physical competitors in that box.
Strict positivity of the actual measured two-probe P₂/2 scalar and the
true four-probe nonspan enter explicitly; localization is derived. -/
theorem native_spring_fixed_box_positive_F7_limit
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (fR : ℝ → F) (fS : NativeGraphParams → F) (A U K q : F)
    (χ : ℝ × ℝ → NativeGraphParams) (D₀ : NativeGraphParams →L[ℝ] F)
    (hn : ContDiffAt ℝ 5 fS (α, κ, 0)) (hD₀ : HasFDerivAt fS D₀ (α, κ, 0))
    (hA₀ : D₀ (nativeGraphBasis 0) = A) (hU₀ : D₀ (nativeGraphBasis 2) = U)
    (hRank : ∀ a b : ℝ, a • A + b • U = 0 → a = 0 ∧ b = 0)
    (hχ : ContDiffAt ℝ 3 χ (0, κ)) (hχ₀ : χ (0, κ) = (α, κ, 0))
    (hMatch : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
      (χ p).2.1 = p.2 ∧ nativeRegularReadout A U (fS (χ p)) = nativeRegularReadout A U (fR p.1))
    (hAxis : ∀ᶠ k in 𝓝 κ, χ (0, k) = (α, k, 0))
    (hShear : ∀ᶠ k in 𝓝 κ,
      HasDerivAt (fun g : ℝ => χ (g, k))
        (-(3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)), 0, 1) 0)
    (P P₁ P₂ : ℝ × ℝ → F) (probe₂ probe₄ : F →L[ℝ] ℝ)
    (hPos : 0 < probe₂ ((1/2 : ℝ) • P₂ (0, κ)))
    (hC : ContinuousAt P₂ (0, κ))
    (hBase : ∀ᶠ k in 𝓝 κ, P (0, k) = 0 ∧ P₁ (0, k) = 0)
    (hDeriv : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
      HasDerivAt (fun g : ℝ => P (g, p.2)) (P₁ p) p.1 ∧
      HasDerivAt (fun g : ℝ => P₁ (g, p.2)) (P₂ p) p.1)
    (hChart : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), 0 < p.1 →
      HasDerivAt (fun k : ℝ => fS (χ (p.1, k))) (P p) p.2)
    (hA₄ : probe₄ A = 0) (hU₄ : probe₄ U = 0) (hK₄ : probe₄ K = 0) (hq : probe₄ q ≠ 0)
    (hExp : ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M → ‖(g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
        (q-nativeProfileNuisance A U K z)‖ ≤ ε) :
    ∃ δ > 0, ∀ (alo ahi klo khi Umax : ℝ),
      α-δ ≤ alo → alo < α → α < ahi → ahi ≤ α + δ →
      κ-δ ≤ klo → klo < κ → κ < khi → khi ≤ κ + δ → 0 < Umax → Umax ≤ δ →
      ∃ z : ℝ × ℝ × ℝ,
        let m := ‖q-nativeProfileNuisance A U K z‖
        let cost := nativeProfileFixedBoxCost
          (s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax)) fR fS
        0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U K w‖) ∧
          Tendsto cost (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (m ^ 2)) ∧
          ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, m ^ 2/2 < cost g := by
  obtain ⟨ri, L, hri, hL, hi⟩ :=
    nativeRegularMatching_uniform_same_spring A U hn hD₀ hA₀ hU₀ hRank
  obtain ⟨rf, B, hrf, hB, hf⟩ := nativeProfile_forward_same_spring hn
  let rad := min ri rf
  have rad0 : 0 < rad := lt_min hri hrf
  have subI : Metric.closedBall ((α, κ, 0) : NativeGraphParams) rad ⊆ Metric.closedBall (α,
    κ, 0) ri :=
    fun _ hx => (Metric.mem_closedBall.mp hx).trans (min_le_left _ _)
  have subF : Metric.closedBall ((α, κ, 0) : NativeGraphParams) rad ⊆ Metric.closedBall (α,
    κ, 0) rf :=
    fun _ hx => (Metric.mem_closedBall.mp hx).trans (min_le_right _ _)
  have nearχ : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ), χ p ∈ Metric.closedBall (α, κ, 0) rad := by
    have ht : Tendsto χ (𝓝 ((0, κ) : ℝ × ℝ)) (𝓝 ((α, κ, 0) : NativeGraphParams)) :=
      hχ₀ ▸ hχ.continuousAt.tendsto
    exact ht.eventually (Metric.closedBall_mem_nhds _ rad0)
  obtain ⟨d, hd, hχm⟩ := Metric.eventually_nhds_iff_ball.mp (nearχ.and hMatch)
  obtain ⟨es, hes, c, hc, hsec⟩ := native_spring_local_F7_secant_from_positive_scalar_anchor
    (fun p => fS (χ p)) P P₁ P₂ probe₂ hPos hC hBase hDeriv hChart
  obtain ⟨ea, J, hea, hJ, ha⟩ := native_spring_actual_adjusted_chart_displacement hα hκ.le
    χ hχ hAxis hShear
  let t := min (min rad es) (min ea (min d κ))
  let δ := t/2
  have ht₀ : 0 < t := lt_min (lt_min rad0 hes) (lt_min hea (lt_min hd hκ))
  have hδ : 0 < δ := half_pos ht₀
  have hδt : δ < t := half_lt_self ht₀
  have hδr : δ ≤ rad := hδt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδs : δ ≤ es := hδt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδa : δ ≤ ea := hδt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ < d := hδt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hδκ : δ < κ := hδt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have t5 : ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ‖fS (α, κ, g)-fR g‖ ≤ (‖q‖+1) * g ^ 4 := by
    filter_upwards [hExp 0 1 zero_lt_one, self_mem_nhdsWithin] with g hg hg₀
    change 0 < g at hg₀
    have hg4 : 0 < g ^ 4 := pow_pos hg₀ _
    have z0 : nativeProfileGradedPath α κ T g (0 : ℝ × ℝ × ℝ) = (α, κ, g) := by
      change (α-3 * nativeProfileDarkSpringSlope α κ T * g * (0 * g ^ 2) + 0 * g ^ 4,
        κ + 0 * g ^ 2, g + 0 * g ^ 4) = _
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
    have ee := hg 0 (by rw [norm_zero])
    rw [z0, map_zero, sub_zero] at ee
    let Z := (g ^ 4)⁻¹ • (fR g-fS (α, κ, g))
    have normZ : ‖Z‖ ≤ ‖q‖+1 := by
      have hn' := norm_sub_norm_le Z q
      change ‖Z-q‖ ≤ 1 at ee
      linarith only [hn', ee]
    change ‖(g ^ 4)⁻¹ • (fR g-fS (α, κ, g))‖ ≤ ‖q‖+1 at normZ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg4), ← div_eq_inv_mul] at normZ
    rw [norm_sub_rev]
    exact (div_le_iff₀ hg4).mp normZ
  refine ⟨δ, hδ, ?_⟩
  intro alo ahi klo khi Umax halt hal hah haht hklt hkl hkh hkht hU hUt
  have hklo : 0 ≤ klo := (sub_nonneg.mpr hδκ.le).trans hklt
  have kDist (k : ℝ) (hk : k ∈ Icc klo khi) : |k-κ| ≤ δ := by
    apply abs_le.mpr
    exact ⟨by linarith [hklt.trans hk.1], by linarith [hk.2.trans hkht]⟩
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax)
  have box : s ⊆ Metric.closedBall (α, κ, 0) rad := by
    intro x hx
    change x.1 ∈ Icc alo ahi ∧ x.2.1 ∈ Icc klo khi ∧ x.2.2 ∈ Icc 0 Umax at hx
    have aDist : |x.1-α| ≤ δ :=
      abs_le.mpr ⟨by linarith [halt.trans hx.1.1], by linarith [hx.1.2.trans haht]⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero, abs_of_nonneg hx.2.2.1]
    exact (max_le aDist (max_le (kDist x.2.1 hx.2.1) (hx.2.2.2.trans hUt))).trans hδr
  have hi' (x : NativeGraphParams) (hx : x ∈ Metric.closedBall (α, κ, 0) rad)
      (y : NativeGraphParams) (hy : y ∈ Metric.closedBall (α, κ, 0) rad) (hxy : x.2.1 = y.2.1) :
      nativeProfileRegularDist x y ≤
        L*‖nativeRegularReadout A U (fS x)-nativeRegularReadout A U (fS y)‖ :=
    hi x (subI hx) y (subI hy) hxy
  have hf' (x : NativeGraphParams) (hx : x ∈ Metric.closedBall (α, κ, 0) rad)
      (y : NativeGraphParams) (hy : y ∈ Metric.closedBall (α, κ, 0) rad) (hxy : x.2.1 = y.2.1) :
      ‖fS x-fS y‖ ≤ B * nativeProfileRegularDist x y :=
    hf x (subF hx) y (subF hy) hxy
  have hfit (g : ℝ) (hg : g ∈ Icc 0 δ) (k : ℝ) (hk : k ∈ Icc klo khi) :
      χ (g, k) ∈ Metric.closedBall (α, κ, 0) rad ∧ (χ (g, k)).2.1 = k ∧
        nativeRegularReadout A U (fS (χ (g, k))) = nativeRegularReadout A U (fR g) := by
    apply hχm (g, k)
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hg.1]
    exact max_lt (hg.2.trans_lt hδd) ((kDist k hk).trans_lt hδd)
  have hse (g : ℝ) (hg : g ∈ Icc 0 δ) (k : ℝ) (hk : k ∈ Icc klo khi) :
      c * g ^ 2*|k-κ| ≤ |probe₂ (fS (χ (g, k)))-probe₂ (fS (χ (g, κ)))| := by
    apply hsec g ⟨hg.1, hg.2.trans hδs⟩ k
    have hh := abs_le.mp ((kDist k hk).trans hδs)
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have adj (g : ℝ) (hg : g ∈ Icc 0 δ) (k : ℝ) (hk : k ∈ Icc klo khi) :
      |(χ (g, k)).1-(χ (g, κ)).1+
        3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T) * g| ≤ J * g ^
          2*|k-κ| ∧
      |(χ (g, k)).2.2-(χ (g, κ)).2.2| ≤ J * g ^ 2*|k-κ| :=
    ha g k hg.1 (hg.2.trans hδa) ((kDist k hk).trans hδa)
  have loc := native_spring_whole_box_localization hα hκ.le hT hal.le hah.le hkl.le hkh.le
    hklo hU hδ hL.le hB hJ hc fR fS A U probe₂ χ box hi' hf' hfit hse adj t5
  obtain ⟨z, hm, hmin, hlim⟩ := nativeProfile_fixed_box_limit_from_graded hal hah hkl hkh hU
    fR fS A U K q probe₄ hA₄ hU₄ hK₄ hq loc hExp
  refine ⟨z, hm, hmin, hlim, ?_⟩
  have hm' : 0 < ‖q-nativeProfileNuisance A U K z‖^2 := pow_pos hm _
  exact hlim.eventually (Ioi_mem_nhds (half_lt_self hm'))

end C173.SpringBridge
