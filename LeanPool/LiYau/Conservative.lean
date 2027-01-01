/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.GLipschitz

/-!
# Lemma `rev-SD`(a): conservativity under (iii) (paper, Section 6.4, `sec:rev-iii`)

* `CKernel.sturm`: Sturm's criterion [Sturm94, Theorem 4] — at most exponential volume growth
  for the (complete) intrinsic distance gives `P_t 1 = 1` a.e.;
* `RevKernel.mass_continuous`: under (iii), `x ↦ ∫ p_s(x,y) dμ(y)` is continuous for
  `0 < s ≤ R₀²` (locally uniform limit of `P_s 1_{B(x₀,n)}`, by (rev-tail));
* `CKernel.conservative_iii`: **Lemma `rev-SD`(a)**, `∫ p_t(x,y) dμ(y) = 1` for all `x`, `t > 0`;
* `CKernel.rev_lipschitz_iii`: **Lemma `rev-SD`(c)** under (iii).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace RevKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : RevKernel X)

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `∫_{B(x₀,n)} p_s(x,·) = P_s 1_{B(x₀,n)}(x)`. -/
lemma int_ball_eq {s : ℝ} (x x0 : X) (r : ℝ) :
    (∫ y in ball x0 r, G.p s x y ∂G.μ) =
      ∫ y, G.p s x y * (ball x0 r).indicator (fun _ => (1 : ℝ)) y ∂G.μ := by
  have : (fun y => G.p s x y * (ball x0 r).indicator (fun _ => (1 : ℝ)) y) =
      (ball x0 r).indicator (fun y => G.p s x y) := by
    funext y; by_cases hy : y ∈ ball x0 r <;> simp [hy]
  rw [this, integral_indicator measurableSet_ball]

/-- Under (iii), `x ↦ ∫ p_s(x,y) dμ(y)` is continuous for `0 < s ≤ R₀²`. -/
theorem mass_continuous
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    {s : ℝ} (hs : 0 < s) (hR0 : 0 < R0) (hsR : s ≤ R0 ^ 2) :
    Continuous fun x => ∫ y, G.p s x y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  -- summability of `b_j` and decay of its tails
  have hsum2 : Summable fun j : ℕ => tailb c Cw (j + 2) :=
    Summable.of_nonneg_of_le (fun j => tailb_nonneg hCw _)
      (fun j => le_mul_of_one_le_left (tailb_nonneg hCw _)
        (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)) (tailb_summable hc hCw)
  have hsum : Summable (tailb c Cw) := (summable_nat_add_iff 2).1 hsum2
  have htail0 : Tendsto (fun k => ∑' j : ℕ, tailb c Cw (j + k)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (tailb c Cw)
  -- the tail estimate in real form
  have htail : ∀ x : X, ∀ k : ℕ, 2 ≤ k →
      ∫ y in (ball x ((k : ℝ) * Real.sqrt s))ᶜ, G.p s x y ∂G.μ ≤ ∑' j : ℕ, tailb c Cw (j + k) := by
    intro x k hk
    have hi : Integrable (fun z => G.p s z x) G.μ :=
      (G.integrable s hs x).congr (Eventually.of_forall fun z => G.symm s x z)
    have hT := G.tail_of_wBE hgeo hc hD hCw hwBE x hs hR0 hsR hk
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => tailb_nonneg hCw _)
      ((summable_nat_add_iff k).2 hsum),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (ae_of_all _ fun z => (G.pos s hs z x).le)] at hT
    have hT' := (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j => tailb_nonneg hCw _)).1 hT
    have e : ∫ y in (ball x ((k : ℝ) * Real.sqrt s))ᶜ, G.p s x y ∂G.μ =
        ∫ z in (ball x ((k : ℝ) * Real.sqrt s))ᶜ, G.p s z x ∂G.μ :=
      setIntegral_congr_fun measurableSet_ball.compl fun z _ => G.symm s x z
    rw [e]; exact hT'
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set F : ℕ → X → ℝ := fun n x =>
    ∫ y, G.p s x y * (ball x0 (n : ℝ)).indicator (fun _ => (1 : ℝ)) y ∂G.μ with hF
  have hFc : ∀ n : ℕ, Continuous (F n) := by
    intro n
    refine G.toTKernel.P_continuous hs (measurable_const.indicator measurableSet_ball)
      (M := 1) (fun y => ?_) ?_
    · by_cases hy : y ∈ ball x0 (n : ℝ) <;> simp [hy]
    · refine HasCompactSupport.intro (isCompact_closedBall x0 (n : ℝ)) fun y hy => ?_
      exact indicator_of_notMem (fun h => hy (ball_subset_closedBall h)) _
  have hdiff : ∀ n : ℕ, ∀ x : X, (∫ y, G.p s x y ∂G.μ) - F n x =
      ∫ y in (ball x0 (n : ℝ))ᶜ, G.p s x y ∂G.μ := by
    intro n x
    rw [hF]; simp only
    rw [← G.int_ball_eq x x0 (n : ℝ), ← integral_add_compl measurableSet_ball
      (G.integrable s hs x)]
    ring
  have hU : TendstoUniformlyOn F (fun x => ∫ y, G.p s x y ∂G.μ) atTop (ball x0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨K0, hK0⟩ := (htail0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    set k := max K0 2 with hk
    have hk2 : 2 ≤ k := le_max_right _ _
    filter_upwards [eventually_ge_atTop ⌈1 + (k : ℝ) * Real.sqrt s⌉₊] with n hn x hx
    have hn' : 1 + (k : ℝ) * Real.sqrt s ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [Real.dist_eq, hdiff n x]
    have hnn : 0 ≤ ∫ y in (ball x0 (n : ℝ))ᶜ, G.p s x y ∂G.μ :=
      setIntegral_nonneg measurableSet_ball.compl fun y _ => (G.pos s hs x y).le
    rw [abs_of_nonneg hnn]
    have hsub : (ball x0 (n : ℝ))ᶜ ⊆ (ball x ((k : ℝ) * Real.sqrt s))ᶜ := by
      intro y hy
      rw [mem_compl_iff, mem_ball, not_lt] at hy ⊢
      have h1 : dist x x0 < 1 := hx
      have := dist_triangle y x x0
      linarith
    calc ∫ y in (ball x0 (n : ℝ))ᶜ, G.p s x y ∂G.μ
        ≤ ∫ y in (ball x ((k : ℝ) * Real.sqrt s))ᶜ, G.p s x y ∂G.μ :=
          setIntegral_mono_set (G.integrable s hs x).integrableOn
            (ae_of_all _ fun y => (G.pos s hs x y).le) (Eventually.of_forall hsub)
      _ ≤ ∑' j : ℕ, tailb c Cw (j + k) := htail x k hk2
      _ < ε := hK0 k (le_max_left _ _)
  exact (hU.continuousOn (Frequently.of_forall fun n => (hFc n).continuousOn)).continuousAt
    (ball_mem_nhds x0 one_pos)

end RevKernel

/-- `RevKernel` with Sturm's conservativity criterion. -/
structure CKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends RevKernel X where
  /-- Sturm's criterion [Sturm94, Theorem 4]: at most exponential volume growth for the complete
  intrinsic distance implies `P_t 1 = 1` a.e. -/
  sturm : (∀ x : X, ∃ a C : ℝ, ∀ R > 0, μ (ball x R) ≤ ENNReal.ofReal (C * Real.exp (a * R))) →
    ∀ t > 0, ∀ᵐ x ∂μ, ∫ y, p t x y ∂μ = 1

namespace CKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CKernel X)

/-- **Lemma `rev-SD`(a)**: under (iii), `∫ p_t(x,y) dμ(y) = 1` for every `x` and `t > 0`. -/
theorem conservative_iii
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) {t : ℝ} (ht : 0 < t) (x : X) : ∫ y, G.p t x y ∂G.μ = 1 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  -- exponential volume growth (Lemma `rev-vol`)
  have hgrowth : ∀ x : X, ∃ a C : ℝ, ∀ R > 0,
      G.μ (ball x R) ≤ ENNReal.ofReal (C * Real.exp (a * R)) := by
    intro z
    refine ⟨4 * Real.log c / R0, c ^ 2 * (G.μ (ball z R0)).toReal, fun R hR => ?_⟩
    have h := rev_vol1 G.μ hgeo hc hD z hR0 le_rfl hR.le
    rw [← ENNReal.ofReal_toReal (G.measure_ball_lt_top z R0).ne,
      ← ENNReal.ofReal_mul (by positivity)] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [show 4 * Real.log c * (R / R0) = 4 * Real.log c / R0 * R by ring]; ring
  have hae := G.sturm hgrowth
  -- a small time
  set s := min t (R0 ^ 2) / 2 with hs_def
  have hs : 0 < s := by positivity
  have hst : s < t := by
    have : min t (R0 ^ 2) ≤ t := min_le_left _ _
    rw [hs_def]; linarith
  have hsR : s ≤ R0 ^ 2 := by
    have : min t (R0 ^ 2) ≤ R0 ^ 2 := min_le_right _ _
    have : 0 < min t (R0 ^ 2) := by positivity
    rw [hs_def]; linarith
  have hcont := G.toRevKernel.mass_continuous hgeo hc hD hCw hwBE hs hR0 hsR
  have hms : ∀ z : X, ∫ y, G.p s z y ∂G.μ = 1 := by
    intro z
    have h1 := nonneg_of_ae_nonneg G.μ (g := fun z => (∫ y, G.p s z y ∂G.μ) - 1)
      (hcont.sub continuous_const)
      (by filter_upwards [hae s hs] with w hw; simp [hw]) z
    have h2 := G.mass_le_one s hs z
    linarith
  -- the semigroup property with `h = 1`
  have hts : 0 < t - s := sub_pos.2 hst
  have hsg := G.toTKernel.lintegral_semigroup hs hts (h := fun _ => (1 : ℝ≥0∞))
    measurable_const x
  simp only [mul_one] at hsg
  rw [show s + (t - s) = t by ring] at hsg
  have hlin : ∀ r > 0, ∀ z : X, ∫⁻ y, ENNReal.ofReal (G.p r z y) ∂G.μ =
      ENNReal.ofReal (∫ y, G.p r z y ∂G.μ) := fun r hr z =>
    (ofReal_integral_eq_lintegral_ofReal (G.integrable r hr z)
      (ae_of_all _ fun y => (G.pos r hr z y).le)).symm
  have hin : ∀ᵐ y ∂G.μ, ENNReal.ofReal (G.p s x y) * ∫⁻ z, ENNReal.ofReal (G.p (t - s) y z) ∂G.μ =
      ENNReal.ofReal (G.p s x y) := by
    filter_upwards [hae (t - s) hts] with y hy
    rw [hlin (t - s) hts y, hy, ENNReal.ofReal_one, mul_one]
  rw [lintegral_congr_ae hin, hlin s hs x, hms x, hlin t ht x] at hsg
  have h3 := congrArg ENNReal.toReal hsg
  rwa [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal
    (integral_nonneg fun y => (G.pos t ht x y).le), eq_comm] at h3

/-- **Lemma `rev-SD`(c) under (iii)**: `|P_tψ - ψ| ≤ M₁ √t Lip(ψ)` for bounded Lipschitz `ψ`,
`0 < t ≤ R₀²`, with `M₁ = 2 + Σ_j (j+3) b_{j+2} < ∞`. -/
theorem rev_lipschitz_iii
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) (x : X) {ψ : X → ℝ} {k : NNReal}
    (hψ : LipschitzWith k ψ) {Mψ : ℝ} (hψb : ∀ y, |ψ y| ≤ Mψ) :
    |(∫ z, G.p t x z * ψ z ∂G.μ) - ψ x| ≤ (k : ℝ) * (Real.sqrt t *
      (2 + ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 3) * tailb c Cw (j + 2))).toReal) :=
  G.toShortTimeKernel.rev_lipschitz hgeo hc hD hCw (G.toRevKernel.hLip_of_wBE hCw hwBE) x ht
    hR0 htR (G.conservative_iii hgeo hc hD hCw hwBE hR0 ht x) hψ hψb

end CKernel

end LiYau
