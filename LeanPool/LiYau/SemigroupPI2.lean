/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SemigroupPI
public import LeanPool.LiYau.PoincareA

/-!
# Proposition `semigroup-PI`: removal of the dilation (paper, Section 6.4, `sec:rev-iii`)

From (rev-weak-PI) (`PIKernel.weak_PI`) and Lemma `remove-dilation`, with the volume
comparisons of Lemma `rev-vol`: under (iii) and the cutoffs of Lemma `rev-cut` (`hcut`),
`(P_{R₀})` holds: `∫_B |f - f_B|² ≤ (32 √κ₀ r)² M D ∫_B Γ(f)` for `B = B(o,r)`, `r ≤ R₀`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- Doubling up to a positive scale gives uniformly locally doubling measures. -/
theorem unifLocDoubling_of_doubling {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {R0 c : ℝ} (hR0 : 0 < R0) (hc : 0 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c
      * μ (ball x r)) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨(c * c).toNNReal, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R0 / 2 by positivity)] with ε hε x
  have h0 : 0 < ε := hε.1
  have h1 : 2 * ε ≤ R0 := by linarith [hε.2]
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 * (2 * ε))) :=
        measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal c * μ (ball x (2 * ε)) := hD x (2 * ε) (by positivity) h1
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c * μ (ball x ε)) :=
        mul_le_mul' le_rfl (hD x ε h0 (by linarith))
    _ ≤ ENNReal.ofReal (c * c) * μ (closedBall x ε) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
        exact mul_le_mul' le_rfl (measure_mono ball_subset_closedBall)

/-- Lebesgue differentiation along chains of closed balls, for uniformly locally doubling
measures. -/
theorem lebesgue_chain' {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {o : X} {r : ℝ}
    {f : X → ℝ} (hf : IntegrableOn f (ball o r) μ) (ε : ℝ) :
    ∀ᵐ x ∂μ, x ∈ ball o r → ∀ (w : ℕ → X) (δ' : ℕ → ℝ), (∀ j, 0 < δ' j) →
      Tendsto δ' atTop (𝓝 0) → (∀ j, dist (w j) x ≤ δ' j / ε) →
      (∀ j, closedBall (w j) (δ' j) ⊆ ball o r) →
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ' j), f y ∂μ) atTop (𝓝 (f x)) := by
  have hf' : LocallyIntegrable ((ball o r).indicator f) μ :=
    (hf.integrable_indicator measurableSet_ball).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := μ) hf' (1 / ε)]
    with x hx hxB w δ' hδpos hδ hdist hsub
  have h1 : Tendsto δ' atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ, Eventually.of_forall hδpos⟩
  have h2 : ∀ᶠ j in atTop, x ∈ closedBall (w j) ((1 / ε) * δ' j) :=
    Eventually.of_forall fun j => by
      rw [mem_closedBall, dist_comm, one_div, inv_mul_eq_div]; exact hdist j
  have := hx w δ' h1 h2
  rw [Set.indicator_of_mem hxB] at this
  refine this.congr fun j => ?_
  rw [setAverage_eq, setAverage_eq,
    setIntegral_congr_fun measurableSet_closedBall
      (fun y hy => Set.indicator_of_mem (hsub j hy) f)]

namespace PIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : PIKernel X)

/-- `ε = 1/(8λ(1+√κ₀))`. -/
noncomputable def epsPI (Cw Ccut : ℝ) : ℝ := 1 / (8 * lamPI Cw Ccut * (1 + Real.sqrt (κ0 Cw)))

/-- **Proposition `semigroup-PI`** (given the cutoffs of Lemma `rev-cut`): under (iii), for
`B = B(o,r)`, `r ≤ R₀`, and `f ∈ 𝓕_loc(W)` with `W ⊇ \bar B` open,
`∫_B |f - f_B|² ≤ (32 √κ₀ r)² M D ∫_B Γ(f)`, where `M`, `D` depend only on the doubling
constant and `ε = epsPI`. -/
theorem semigroup_PI
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw Ccut : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (hCcut : 0 ≤ Ccut)
    (hcut : ∀ (z : X) (r : ℝ), 0 < r → r ≤ R0 → ∃ χ : X → ℝ, Continuous χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball z (r / 2), χ x = 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball z r ∧ G.Lb χ (Ccut / r ^ 2))
    (o : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R0)
    {W : Set X} (hW : IsOpen W) (hBW : closure (ball o r) ⊆ W)
    {f : X → ℝ} (hfF : G.Floc W f) (hfm : Measurable f) (hfi : IntegrableOn f (ball o r) G.μ) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ (2 : ℝ) ∂G.μ ≤
      ENNReal.ofReal (8 * (4 * Real.sqrt (κ0 Cw)) * r) ^ (2 : ℝ) *
        (ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 3)) *
          ENNReal.ofReal (c * epsPI Cw Ccut ^ (-Real.logb 2 c)) *
          ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 4))) *
        ∫⁻ z in ball o r, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ (2 : ℝ) ∂G.μ := by
  have := G.isOpenPosMeasure
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := unifLocDoubling_of_doubling hR0 (by linarith) hD
  set lam := lamPI Cw Ccut with hlam
  have hlam2 : 2 ≤ lam := by
    rw [hlam, lamPI]; linarith [Real.sqrt_nonneg (8 * Ccut * κ0 Cw)]
  set q := Real.sqrt (κ0 Cw) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hκq : κ0 Cw = q ^ 2 := by rw [hq, Real.sq_sqrt (by rw [κ0]; positivity)]
  set ε := epsPI Cw Ccut with hεdef
  have hden : 0 < 8 * lam * (1 + q) := by positivity
  have hε : 0 < ε := by rw [hεdef, epsPI]; exact div_pos one_pos hden
  have hεden : ε * (8 * lam * (1 + q)) = 1 := by
    rw [hεdef, epsPI, ← hlam, ← hq, one_div, inv_mul_cancel₀ hden.ne']
  have hel : 4 * lam * ε ≤ 1 := by nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hg : Measurable fun z => ENNReal.ofReal (Real.sqrt (G.Γ f z)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt
  refine remove_dilation (μ := G.μ) hgeo hr hε (by linarith) hel (by positivity)
      (fun z ρ hρ => (measure_ball_pos G.μ z hρ).ne') (fun z ρ => (G.measure_ball_lt_top z ρ).ne)
      ?_ ?_ hfi hg (by norm_num : (1 : ℝ) ≤ 2) ?_ (lebesgue_chain' hfi ε)
  · -- hV
    intro z ρ hρ hρr
    have h1 := rev_vol1 G.μ hgeo hc hD z hρ (hρr.trans hrR) (R := 3 * ρ) (by positivity)
    rw [show 3 * ρ / ρ = 3 by field_simp] at h1
    have h3 := rev_vol3 G.μ hc hD z hρ (hρr.trans hrR) hε hε1
    calc G.μ (ball z (3 * ρ)) ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 3)) *
          G.μ (ball z ρ) := h1
      _ ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 3)) *
          (ENNReal.ofReal (c * ε ^ (-Real.logb 2 c)) * G.μ (ball z (ε * ρ))) :=
          mul_le_mul' le_rfl h3
      _ = _ := by ring
  · -- hD
    intro x z ρ hρ hρ2 hxz
    have hsub : ball z ρ ⊆ ball x (2 * ρ) := by
      intro y hy; rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < 2 * ρ := by rw [dist_comm z x]; linarith
    have hρh : ρ / 2 ≤ R0 := by linarith
    have h1 := rev_vol1 G.μ hgeo hc hD x (half_pos hρ) hρh (R := 2 * ρ) (by positivity)
    rw [show 2 * ρ / (ρ / 2) = 4 by field_simp; ring] at h1
    calc G.μ (ball z ρ) ≤ G.μ (ball x (2 * ρ)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 4)) * G.μ (ball x (ρ / 2)) := h1
      _ ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * 4)) * G.μ (ball x ρ) :=
          mul_le_mul' le_rfl (measure_mono (ball_subset_ball (by linarith)))
  · -- hPI from (rev-weak-PI)
    intro c0 s hs0 hs hsub
    have hBo : ball o r ⊆ W := subset_closure.trans hBW
    have hls : lam * s ≤ r / 4 := by
      have : lam * s ≤ lam * (2 * ε * r) := mul_le_mul_of_nonneg_left hs (by linarith)
      nlinarith
    have hqs : q * s ≤ r / 4 := by
      have : q * s ≤ q * (2 * ε * r) := mul_le_mul_of_nonneg_left hs hq0
      nlinarith
    have hlr : lamPI Cw Ccut * s ≤ R0 := by rw [← hlam]; linarith
    have hκs : κ0 Cw * s ^ 2 ≤ R0 ^ 2 := by
      rw [hκq]
      have : (q * s) ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    have hcl : closure (ball c0 (lamPI Cw Ccut * s)) ⊆ W :=
      (closure_ball_subset_closedBall).trans (hsub.trans hBo)
    have hcs : ball c0 s ⊆ ball o r := fun y hy =>
      hsub (mem_closedBall.mpr ((mem_ball.mp hy).le.trans
        (le_mul_of_one_le_left hs0.le (by linarith))))
    have hw := G.weak_PI hgeo hc hD hCw hwBE hR0 hCcut hcut c0 hs0 hlr hκs hW hcl hfF hfm
      (hfi.mono_set hcs)
    have e1 : ∀ x, ENNReal.ofReal |f x - ⨍ y in ball c0 s, f y ∂G.μ| ^ (2 : ℝ) =
        ENNReal.ofReal ((f x - ⨍ y in ball c0 s, f y ∂G.μ) ^ 2) := fun x => by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have e2 : ∀ z, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ (2 : ℝ) = ENNReal.ofReal (G.Γ f z) :=
      fun z => by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (G.Γ_nonneg _ _)]
    have e3 : ENNReal.ofReal (4 * q * s) ^ (2 : ℝ) = ENNReal.ofReal (16 * κ0 Cw * s ^ 2) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), hκq]; congr 1; ring
    simp_rw [e1, e2, e3]
    exact hw

end PIKernel

end LiYau
