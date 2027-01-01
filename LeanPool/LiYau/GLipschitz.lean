/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Variance
public import LeanPool.LiYau.RevSD

/-!
# (G-Lipschitz): from the weak Bakry–Émery estimate to Lipschitz bounds (paper, Section 6.4,
  `sec:rev-iii`)

* `lipschitz_of_local`: on a geodesic space, a function which is `k`-Lipschitz near every point
  for every `k > K` is globally `K`-Lipschitz (comparison along a curve, Dini derivatives);
* `TKernel.P_continuous`: `P_t g` is continuous for bounded Borel `g` with compact support;
* `VKernel.wBE_lipschitz`: (G-Lipschitz), `|P_t g(x) - P_t g(w)| ≤ C/√t ‖g‖_∞ d(x,w)`, from
  (wBE) by Lemma `Lipschitz-calculus`(c) (field `slope`);
* `RevKernel`: `VKernel` and `ShortTimeKernel` together; `hLip_of_wBE`, `tail_of_wBE`,
  `moment_of_wBE`: Lemma `rev-SD`(b) and the first moment under (iii).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- Integrate a distance-dependent local Lipschitz bound along a geodesic. -/
theorem radial_lipschitz {X : Type*} [MetricSpace X] [GeodesicSpace X] {f : X → ℝ}
    (y : X) {L B : ℝ → ℝ} (hL : ∀ r, 0 ≤ L r)
    (hB : ∀ r, HasDerivAt B (L r) r)
    (hloc : ∀ x : X, ∀ k : NNReal, L (dist y x) < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k f V)
    (x : X) : f x - f y ≤ B (dist y x) - B 0 := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := GeodesicSpace.exists_curve y x
  set D := dist y x with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => by
    have := hL (dist y z)
    obtain ⟨V, hV, hL⟩ := hloc z (L (dist y z) + 1).toNNReal
      (by rw [Real.coe_toNNReal _ (by linarith)]; linarith)
    exact hL.continuousOn.continuousAt hV
  have hγc : Continuous γ := by
    refine (LipschitzWith.of_dist_le_mul (K := D.toNNReal) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ hD0, Real.dist_eq]; exact hγ a b
  set φ : ℝ → ℝ := fun r => f (γ r) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := (hfc.comp hγc).continuousOn
  let H := fun r => φ 0 + B (D*r) - B 0
  have hd (r : ℝ) : HasDerivAt H (L (D*r)*D) r := by
    have j := (hB (D*r)).comp r ((hasDerivAt_id' r).const_mul D)
    simp only [mul_one] at j
    exact (j.const_add (φ 0)).sub_const (B 0)
  have hc : ContinuousOn H (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt).continuousOn
  have hw : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivWithinAt H (L (D*r)*D) (Ici r) r :=
    fun r _ => (hd r).hasDerivWithinAt
  have hbound : ∀ r ∈ Ico (0 : ℝ) 1, ∀ ρ, L (D*r) * D < ρ → ∃ᶠ z in 𝓝[>] r, slope φ r z < ρ := by
    intro r hr ρ hρ
    have e : dist y (γ r) = D*r := by
      have i := hγ 0 r
      have j := hγ 1 r
      rw [hγ0,zero_sub,abs_neg,abs_of_nonneg hr.1] at i
      rw [hγ1,abs_of_pos (sub_pos.mpr hr.2),dist_comm] at j
      have a : D ≤ dist y (γ r) + dist (γ r) x := dist_triangle _ _ _
      nlinarith
    let K := L (D*r)
    have hK : 0 ≤ K := hL _
    change K * D < ρ at hρ
    set ε := (ρ - K * D) / (D + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hkD : (K + ε) * D < ρ := by
      have : ε * D < ρ - K * D := by
        rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    obtain ⟨V, hV, hL⟩ := hloc (γ r) (K + ε).toNNReal
      (by rw [e,Real.coe_toNNReal _ (by linarith)]; change K < K + ε; linarith)
    obtain ⟨e, he, heV⟩ := Metric.mem_nhds_iff.1 hV
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (show r < r + e / (D + 1) by
      have : 0 < e / (D + 1) := div_pos he (by linarith)
      linarith)] with z hz
    have hzr : 0 < z - r := sub_pos.2 hz.1
    have hdz : dist (γ z) (γ r) ≤ D * (z - r) := by
      have := hγ z r; rwa [abs_of_pos hzr] at this
    have hzV : γ z ∈ V := heV (by
      rw [mem_ball]
      have h2 : z - r < e / (D + 1) := by linarith [hz.2]
      have h3 : D * (z - r) < e := by
        rw [lt_div_iff₀ (by linarith)] at h2; nlinarith
      linarith)
    have hrV : γ r ∈ V := heV (mem_ball_self he)
    have h4 := hL.dist_le_mul (γ z) hzV (γ r) hrV
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq] at h4
    rw [slope_def_field, div_lt_iff₀ hzr]
    have h5 : φ z - φ r ≤ (K + ε) * (D * (z - r)) :=
      (le_abs_self _).trans (h4.trans (mul_le_mul_of_nonneg_left hdz (by linarith)))
    nlinarith
  have cmp := image_le_of_liminf_slope_right_le_deriv_boundary hφc
    (by simp [H] : φ 0 ≤ H 0) hc hw hbound (right_mem_Icc.2 zero_le_one)
  simp only [H,hφ,hγ0,hγ1,mul_one] at cmp
  change f x - f y ≤ B D - B 0
  linarith

/-- One direction of `lipschitz_of_local`. -/
lemma lipschitz_of_local_aux {X : Type*} [MetricSpace X] [GeodesicSpace X] {f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hloc : ∀ x : X, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k f V)
    (x y : X) : f x - f y ≤ K * dist x y := by
  have z := radial_lipschitz (f := f) y (L := fun _ => K) (B := fun r => K*r)
    (fun _ => hK) (fun r => by simpa using (hasDerivAt_id' r).const_mul K) hloc x
  rwa [mul_zero,sub_zero,dist_comm] at z

/-- On a geodesic space, a function which is `k`-Lipschitz near every point for every `k > K`
is `K`-Lipschitz. -/
theorem lipschitz_of_local {X : Type*} [MetricSpace X] [GeodesicSpace X] {f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hloc : ∀ x : X, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k f V)
    (x y : X) : |f x - f y| ≤ K * dist x y := by
  have hneg : ∀ x : X, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k (fun z => -f z) V := by
    intro z k hk
    obtain ⟨V, hV, hL⟩ := hloc z k hk
    exact ⟨V, hV, LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, show -f a - -f b = -(f a - f b) by ring, abs_neg, ← Real.dist_eq]
      exact hL.dist_le_mul a ha b hb⟩
  have h1 := lipschitz_of_local_aux hK hloc x y
  have h2 := lipschitz_of_local_aux hK hneg x y
  rw [abs_le]; constructor <;> linarith

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- `P_t g` is continuous for bounded Borel `g` with compact support. -/
theorem P_continuous {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    Continuous fun x => ∫ y, G.p t x y * g y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have hK : IsCompact (closedBall x0 1 ×ˢ tsupport g) := (isCompact_closedBall x0 1).prod hgc
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn (G.p_joint ht).continuousOn
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x0)
  set F : X → ℝ := fun y => M * max Cb 0 * (tsupport g).indicator (fun _ => (1 : ℝ)) y with hF
  have hFi : Integrable F G.μ :=
    ((integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr
      (integrableOn_const hgc.measure_lt_top.ne)).const_mul _
  refine continuousAt_of_dominated (bound := F) ?_ ?_ hFi ?_
  · exact Eventually.of_forall fun x =>
      ((G.p_cont ht x).measurable.mul hgm).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x0 one_pos] with x hx
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ tsupport g
    · rw [hF]; simp only [indicator_of_mem hy, mul_one]
      have h1 : ‖G.p t x y‖ ≤ max Cb 0 := (hCb (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul h1 (by rw [Real.norm_eq_abs]; exact hM y) (norm_nonneg _)
        (le_max_right _ _)
    · rw [hF]; simp only [indicator_of_notMem hy, mul_zero, image_eq_zero_of_notMem_tsupport hy,
        norm_zero, le_refl]
  · exact ae_of_all _ fun y =>
      (((G.p_joint ht).comp (continuous_id.prodMk continuous_const)).continuousAt).mul
        continuousAt_const

end TKernel

namespace VKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : VKernel X)

omit [SecondCountableTopology X] in
/-- **(G-Lipschitz)**: under (wBE) at time `t`, `P_t g` is `C_w‖g‖_∞/√t`-Lipschitz, for bounded
Borel `g` with compact support. -/
theorem wBE_lipschitz {Cw : ℝ} (hCw : 0 ≤ Cw) {t : ℝ} (ht : 0 < t)
    (hwBE : ∀ g : X → ℝ, Measurable g → ∀ M : ℝ, (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    {g : X → ℝ} (hgm : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g)
    (x w : X) :
    |(∫ y, G.p t x y * g y ∂G.μ) - ∫ y, G.p t w y * g y ∂G.μ| ≤
      Cw / Real.sqrt t * M * dist x w := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  set K := Cw / Real.sqrt t * M with hK
  have hK0 : 0 ≤ K := by positivity
  have hcont := G.toTKernel.P_continuous ht hgm hM hgc
  have hF := G.P_Floc t ht g hgm ⟨M, hM⟩ hgc
  have hae : ∀ᵐ y ∂G.μ.restrict univ,
      G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) y ≤ (fun _ => K ^ 2) y := by
    rw [Measure.restrict_univ]
    filter_upwards [hwBE g hgm M hM hgc] with y hy
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    rwa [Real.sq_sqrt (G.Γ_nonneg _ _)] at h2
  refine lipschitz_of_local (f := fun x => ∫ y, G.p t x y * g y ∂G.μ) hK0 (fun x0 k hk => ?_) x w
  exact G.slope isOpen_univ hcont.continuousOn hF continuousOn_const hae (mem_univ x0)
    (by rw [Real.sqrt_sq hK0]; exact hk)

end VKernel

/-- The kernel interface of Section 6.4 adds the Davies–Gaffney estimate to `VKernel`. -/
structure RevKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends VKernel X, ShortTimeKernel X

/-- The short-time heat-kernel data used by the reverse estimates. -/
add_decl_doc RevKernel.toShortTimeKernel

namespace RevKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : RevKernel X)

omit [SecondCountableTopology X] in
/-- (G-Lipschitz) for indicators of bounded Borel sets, in the form used in `RevSD`. -/
theorem hLip_of_wBE {R0 Cw : ℝ} (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M) :
    ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ E : Set X, MeasurableSet E →
      Bornology.IsBounded E → ∀ x w : X,
      |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤ Cw / Real.sqrt t * dist x w := by
  intro t ht htR E hE hEb x w
  set g := E.indicator (fun _ => (1 : ℝ)) with hg
  have hgm : Measurable g := measurable_const.indicator hE
  have hgb : ∀ y, |g y| ≤ 1 := fun y => by
    by_cases hy : y ∈ E <;> simp [hg, hy]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro hEb.isCompact_closure fun y hy => ?_
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  have e : ∀ v : X, (∫ z in E, G.p t z v ∂G.μ) = ∫ y, G.p t v y * g y ∂G.μ := by
    intro v
    have : (fun y => G.p t v y * g y) = E.indicator (fun y => G.p t y v) := by
      funext y; by_cases hy : y ∈ E <;> simp [hg, hy, G.symm t v y]
    rw [this, integral_indicator hE]
  rw [e x, e w]
  have := G.toVKernel.wBE_lipschitz hCw ht (hwBE t ht htR) hgm hgb hgc x w
  rwa [mul_one] at this

/-- **Lemma `rev-SD`(b) under (iii)**: doubling and (wBE) give
`∫_{X∖B(x,n√t)} p_t(x,·) ≤ Σ_j b_{j+n}` for `n ≥ 2`, `0 < t ≤ R₀²`. -/
theorem tail_of_wBE
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ z in (ball x ((n : ℝ) * Real.sqrt t))ᶜ, ENNReal.ofReal (G.p t z x) ∂G.μ ≤
      ∑' j : ℕ, ENNReal.ofReal (tailb c Cw (j + n)) :=
  G.toShortTimeKernel.tail_bound hgeo hc hD hCw (G.hLip_of_wBE hCw hwBE) x ht hR0 htR hn

/-- First moment under (iii): `∫ d(x,y) p_t(x,y) dμ(y) ≤ M₁ √t`, `M₁ < ∞`. -/
theorem moment_of_wBE
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (x : X) {t : ℝ} (ht : 0 < t) (hR0 : 0 < R0) (htR : t ≤ R0 ^ 2) :
    ∫⁻ z, ENNReal.ofReal (dist z x) * ENNReal.ofReal (G.p t z x) ∂G.μ ≤
      ENNReal.ofReal (Real.sqrt t) *
        (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))) := by
  have hi : Integrable (fun z => G.p t z x) G.μ :=
    (G.integrable t ht x).congr (Eventually.of_forall fun z => G.symm t x z)
  have hmass : ∫⁻ z, ENNReal.ofReal (G.p t z x) ∂G.μ ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (G.pos t ht z x).le)]
    refine ENNReal.ofReal_le_one.2 ?_
    have e : (fun z => G.p t z x) = fun z => G.p t x z := funext fun z => G.symm t z x
    rw [e]; exact G.mass_le_one t ht x
  exact G.toShortTimeKernel.moment_bound hgeo hc hD hCw (G.hLip_of_wBE hCw hwBE) x ht hR0 htR
    hmass

end RevKernel

end LiYau
