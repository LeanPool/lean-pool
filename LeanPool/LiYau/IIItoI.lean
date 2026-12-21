/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoissonEst

/-!
# Theorem C: (iii) ⇒ (PE), (P), (PHI) ⇒ (i) (paper, Sections 7.3 and 7.5)

* `PE_iii`: the interior Poisson estimate (PE) up to `R₀` under (iii), from
  `poisson_est` and a countable covering;
* `poincR0_iii`: `(P_{R₀})` from Proposition `semigroup-PI`;
* `iii_to_i`: **Theorem C, (iii) ⇒ (i)**: volume doubling and (wBE) up to `R₀` give
  `LY(A, Λ, δ)`, through (PHI) (`local_PHI`, [HSC01]) and Proposition `hub-LY`(b).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

/-- The constant of (PE): `C_PE = 48(C_w/e + 2C_w e C_cut) + 2C_w e`. -/
noncomputable def CPE (c Cw : ℝ) : ℝ :=
  48 * (Cw / G.toPEKernel.eta2 c Cw + 2 * Cw * G.toPEKernel.eta2 c Cw * G.cutC c Cw) +
    2 * Cw * G.toPEKernel.eta2 c Cw

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma eta2_pos {c Cw : ℝ} (hCw : 0 ≤ Cw) : 0 < G.toPEKernel.eta2 c Cw := by
  unfold PEKernel.eta2
  have := mul_nonneg hCw (Real.sqrt_nonneg (G.cutΓ c Cw))
  exact div_pos one_pos (by linarith)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma CPE_nonneg {c Cw : ℝ} (hCw : 0 ≤ Cw) : 0 ≤ G.CPE c Cw := by
  have he := G.eta2_pos (c := c) hCw
  have := G.cutC_nonneg c Cw
  unfold CPE; positivity

/-- **(PE) under (iii)**: the interior Poisson estimate up to the radius `R₀`. -/
theorem PE_iii
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw r1 CPH : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (hr1 : 0 < r1) (hCPH : 1 ≤ CPH) (hPHI : G.S.PHI r1 CPH) :
    G.S.PE R0 (G.CPE c Cw) := by
  intro z r hr hrR f gf M M' hP hM hM'
  rw [G.S_μ, G.S_Γ]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have hw : ∀ w : D, ∀ᵐ x ∂G.μ, (w : X) ∈ ball z (3 * r / 2) → x ∈ ball (w : X) (r / 2 / 8) →
      Real.sqrt (G.Γ f x) ≤ 24 / (r / 2) * G.toPEKernel.A2 c Cw M M' (r / 2 / 4) := by
    intro w
    by_cases hwB : (w : X) ∈ ball z (3 * r / 2)
    · have hsub : ball (w : X) (r / 2) ⊆ ball z (2 * r) := by
        intro y hy; rw [mem_ball] at hy hwB ⊢
        have := dist_triangle y w z; linarith
      have hP' := G.Poisson_mono _ _ _ _ hP isOpen_ball hsub
      have h := G.poisson_est hgeo hc hD hCw hwBE hR0 hr1 hCPH hPHI (o := w) (ρ := r / 2)
        (by positivity) (by linarith) hP' (fun y hy => hM y (hsub hy))
        (fun y hy => hM' y (hsub hy))
      filter_upwards [h] with x hx _ hx'; exact hx hx'
    · exact ae_of_all _ fun x h => absurd h hwB
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_all_iff.2 hw] with y hy hyB
  obtain ⟨w, hwD, hyw⟩ := hDd.exists_dist_lt y (show 0 < r / 2 / 8 by positivity)
  have hwB : w ∈ ball z (3 * r / 2) := by
    rw [mem_ball] at hyB ⊢; have := dist_triangle w y z; rw [dist_comm w y] at this; linarith
  have hb := hy ⟨w, hwD⟩ hwB (by rw [mem_ball]; exact hyw)
  have he := G.eta2_pos (c := c) hCw
  have hCc := G.cutC_nonneg c Cw
  have e1 : 24 / (r / 2) * G.toPEKernel.A2 c Cw M M' (r / 2 / 4) =
      48 * (Cw / G.toPEKernel.eta2 c Cw + 2 * Cw * G.toPEKernel.eta2 c Cw * G.cutC c Cw) *
        (M / r) + 3 / 2 * Cw * G.toPEKernel.eta2 c Cw * (r * M') := by
    unfold PEKernel.A2; field_simp; ring
  rw [e1] at hb
  refine hb.trans ?_
  unfold CPE
  have h1 : 0 ≤ M / r := by positivity
  have h2 : 0 ≤ r * M' := by positivity
  have h3 : 3 / 2 * Cw * G.toPEKernel.eta2 c Cw ≤ 2 * Cw * G.toPEKernel.eta2 c Cw := by
    nlinarith [mul_nonneg hCw he.le]
  have h4 : 0 ≤ 48 * (Cw / G.toPEKernel.eta2 c Cw +
      2 * Cw * G.toPEKernel.eta2 c Cw * G.cutC c Cw) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hCw he.le) h2, mul_nonneg h4 h2,
    mul_nonneg (mul_nonneg hCw he.le) h1, mul_le_mul_of_nonneg_right h3 h2]

variable [BorelSpace X]

/-- The Poincaré constant obtained from Proposition `semigroup-PI`. -/
noncomputable def CPoinc (c Cw : ℝ) : ℝ :=
  (8 * (4 * Real.sqrt (PIKernel.κ0 Cw))) ^ 2 *
    ((c ^ 2 * Real.exp (4 * Real.log c * 3)) *
      (c * PIKernel.epsPI Cw (G.cutC c Cw) ^ (-Real.logb 2 c)) *
      (c ^ 2 * Real.exp (4 * Real.log c * 4)))

/-- **(P_{R₀}) under (iii)**, in the form `PoincR0`. -/
theorem poincR0_iii
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) : PoincR0 G.μ G.Γ G.Floc R0 (G.CPoinc c Cw) := by
  intro o r hr hrR W hW hBW f hfF hfm hfi
  have h := G.toCutKernel.semigroup_PI_iii hgeo hc hD hCw hwBE hR0 o hr hrR hW hBW hfF hfm hfi
  refine h.trans (le_of_eq ?_)
  have hε : 0 ≤ PIKernel.epsPI Cw (G.cutC c Cw) := by
    unfold PIKernel.epsPI PIKernel.lamPI PIKernel.κ0; positivity
  have k1 : 0 ≤ c ^ 2 * Real.exp (4 * Real.log c * 3) := by positivity
  have k2 : 0 ≤ c * PIKernel.epsPI Cw (G.cutC c Cw) ^ (-Real.logb 2 c) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hε _)
  have k3 : 0 ≤ c ^ 2 * Real.exp (4 * Real.log c * 4) := by positivity
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul k1,
    ← ENNReal.ofReal_mul (mul_nonneg k1 k2), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold CPoinc; ring

/-- **Theorem C, (iii) ⇒ (i)**: volume doubling and the weak Bakry–Émery estimate up to `R₀`
give the kernel Li–Yau inequality `LY(A, Λ, δ)`. -/
theorem iii_to_i
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) :
    ∃ A Λ δ : ℝ, 0 ≤ A ∧ 0 ≤ Λ ∧ 1 ≤ δ ∧ G.LY A Λ δ := by
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI_at R0 c (G.CPoinc c Cw) hR0 hc hD
    (G.poincR0_iii hgeo hc hD hCw hwBE hR0)
  set r1 := c' * R0 with hr1
  have hr10 : 0 < r1 := by positivity
  set r0 := min r1 R0 with hr0
  have hr00 : 0 < r0 := lt_min hr10 hR0
  have hPHI0 : G.S.PHI r0 CPH := fun s z r hr hrr =>
    hPHI s z r hr (hrr.trans (min_le_left _ _))
  have hPE := G.PE_iii hgeo hc hD hCw hwBE hR0 hr10 hCPH hPHI
  have hPE0 : G.S.PE r0 (G.CPE c Cw) := fun z r hr hrr =>
    hPE z r hr (hrr.trans (min_le_right _ _))
  set CP := G.CPE c Cw with hCP
  have hCP0 : 0 ≤ CP := G.CPE_nonneg hCw
  set δ := max 1 (9 * (8 * CP * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  have hθ := theta0_nonneg (b := 3) hCPH
  refine ⟨δ * K * 4, δ * K * (1 / r0 ^ 2), δ, by positivity, by positivity, le_max_left _ _,
    fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩⟩
  have h := G.S.hub_kernel hr00 hPHI0 hPE0 hCPH hCP0 (p := G.p) (p' := G.p') (x := x)
    (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
  rw [G.S_μ, G.S_Γ] at h
  filter_upwards [h] with y hy
  change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
    δ * K * (1 / r0 ^ 2) + δ * K * 4 / t
  have e : δ * K * (4 / t + 1 / r0 ^ 2) = δ * K * (1 / r0 ^ 2) + δ * K * 4 / t := by ring
  linarith

end LinkKernel

end LiYau
