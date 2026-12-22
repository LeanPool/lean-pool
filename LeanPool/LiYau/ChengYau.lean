/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremC

/-!
# Theorem C: (iii) ⇒ (ii), the Cheng–Yau estimate (paper, Section 6.4, `sec:rev-iii`)

`CYKernel` adds to `LinkKernel` that continuous weakly harmonic functions on `U` are
(time-independent) regular solutions on cylinders over `U` (Definition `regular-solution`).

* `CY`: the Cheng–Yau estimate `(CY_{R₀})` for continuous positive weakly harmonic functions;
* `elliptic_harnack`: Lemma `local-PHI`(c), from (PHI) applied to `u` as a solution which does
  not depend on time;
* `cheng_yau`: (iii) ⇒ `(CY_{R₀})`, by Proposition `smoothing-poisson` with `Lu = 0`, the
  elliptic Harnack inequality and the chain rule;
* `iii_to_ii`: **Theorem C, (iii) ⇒ (ii)**.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- `LinkKernel` in which continuous harmonic functions are regular solutions. -/
structure CYKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends LinkKernel X where
  harmonic_sol : ∀ (U : Set X) (u : X → ℝ), IsOpen U → S.Poisson U u (fun _ => 0) →
    ContinuousOn u U → ∀ K : Set (ℝ × X), (∀ q ∈ K, q.2 ∈ U) →
    S.Sol K (fun _ y => u y) (fun _ _ => 0)

namespace CYKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CYKernel X)

/-- The Cheng–Yau estimate `(CY_{R₀})` with constant `C`, for continuous positive weakly
harmonic functions. -/
def CY (R0 C : ℝ) : Prop :=
  ∀ (o : X) (r : ℝ), 0 < r → r ≤ R0 → ∀ u : X → ℝ,
    G.S.Poisson (ball o (2 * r)) u (fun _ => 0) → ContinuousOn u (ball o (2 * r)) →
    (∀ y ∈ ball o (2 * r), 0 < u y) →
    ∀ᵐ y ∂G.μ, y ∈ ball o r → Real.sqrt (G.Γ (fun x => Real.log (u x)) y) ≤ C / r

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Lemma `local-PHI`(c): `u(y) ≤ C_PH u(y')` on `B(w,ρ)` for a continuous positive weakly
harmonic `u` near `\bar B(w,2ρ)`, `ρ ≤ r₁`. -/
theorem elliptic_harnack {r1 CPH : ℝ} (hPHI : G.S.PHI r1 CPH) {U : Set X} (hU : IsOpen U)
    {u : X → ℝ} (hP : G.S.Poisson U u (fun _ => 0)) (hcu : ContinuousOn u U)
    (hpos : ∀ y ∈ U, 0 < u y) {w : X} {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r1)
    (hsub : closedBall w (2 * ρ) ⊆ U) :
    ∀ y ∈ ball w ρ, ∀ y' ∈ ball w ρ, u y ≤ CPH * u y' := by
  intro y hy y' hy'
  have hsol := G.harmonic_sol U u hU hP hcu (Icc (0 - 4 * ρ ^ 2) 0 ×ˢ closedBall w (2 * ρ))
    (fun q hq => hsub hq.2)
  exact hPHI 0 w ρ hρ hρr _ _ hsol (fun q hq => (hpos _ (hsub hq.2)).le)
    (0 - 3 * ρ ^ 2, y) ⟨⟨by nlinarith, by nlinarith⟩, hy⟩ (0, y') ⟨⟨by nlinarith, le_rfl⟩, hy'⟩

/-- The Cheng–Yau constant: `96 C_PH² K_A max(1, R₀/r₁)`, `K_A = C_w/e + 2C_w e C_cut`. -/
noncomputable def CCY (c Cw CPH R0 r1 : ℝ) : ℝ :=
  96 * CPH ^ 2 * (Cw / G.toPEKernel.eta2 c Cw + 2 * Cw * G.toPEKernel.eta2 c Cw * G.cutC c Cw) *
    max 1 (R0 / r1)

/-- **(iii) ⇒ `(CY_{R₀})`**. -/
theorem cheng_yau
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
    G.CY R0 (G.CCY c Cw CPH R0 r1) := by
  intro o r hr hrR u hP hcu hpos
  set s := min r r1 / 8 with hs
  have hs0 : 0 < s := by positivity
  have hsr : s ≤ r / 8 := by rw [hs]; have := min_le_left r r1; linarith
  have hsr1 : s ≤ r1 / 8 := by rw [hs]; have := min_le_right r r1; linarith
  set e := G.toPEKernel.eta2 c Cw with he
  have he0 : 0 < e := G.toLinkKernel.eta2_pos hCw
  set KA := Cw / e + 2 * Cw * e * G.cutC c Cw with hKA
  have hKA0 : 0 ≤ KA := by have := G.cutC_nonneg c Cw; positivity
  -- the chain rule for `log u`
  have hsolK := G.harmonic_sol _ u isOpen_ball hP hcu ({0} ×ˢ ball o (2 * r))
    (fun q hq => hq.2)
  have hlog := G.S.chain_log hsolK (fun q hq => hpos _ hq.2) 0 (ball o (2 * r)) isOpen_ball
    (subset_refl _)
  rw [G.S_μ, G.S_Γ, ae_restrict_iff' measurableSet_ball] at hlog
  -- local estimates on balls `B(w, s/4)`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have hw : ∀ w : D, ∀ᵐ x ∂G.μ, (w : X) ∈ ball o (3 * r / 2) → x ∈ ball (w : X) (s / 4) →
      Real.sqrt (G.Γ u x) ≤ 12 / s * KA * (CPH * u w) := by
    intro w
    by_cases hwB : (w : X) ∈ ball o (3 * r / 2)
    · have hsub4 : closedBall (w : X) (2 * (2 * s)) ⊆ ball o (2 * r) := by
        intro y hy; rw [mem_closedBall] at hy; rw [mem_ball] at hwB ⊢
        have := dist_triangle y w o; linarith
      have hsub2 : ball (w : X) (2 * s) ⊆ ball o (2 * r) :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hsub4)
      have hH := G.elliptic_harnack hPHI isOpen_ball hP hcu hpos (w := w) (ρ := 2 * s)
        (by positivity) (by linarith) hsub4
      have hP' := G.Poisson_mono _ _ _ _ hP isOpen_ball hsub2
      have h := G.toLinkKernel.poisson_est hgeo hc hD hCw hwBE hR0 hr1 hCPH hPHI
        (o := w) (ρ := 2 * s) (by positivity) (by linarith) hP' (S := CPH * u w) (M' := 0)
        (fun y hy => by
          rw [abs_of_pos (hpos y (hsub2 hy))]; exact hH y hy w (mem_ball_self (by positivity)))
        (fun y _ => by simp)
      filter_upwards [h] with x hx _ hx'
      have hx2 : x ∈ ball (w : X) (2 * s / 8) := by
        rw [mem_ball] at hx' ⊢; linarith
      refine (hx hx2).trans (le_of_eq ?_)
      unfold PEKernel.A2; rw [← he, hKA]; field_simp; ring
    · exact ae_of_all _ fun x h => absurd h hwB
  filter_upwards [ae_all_iff.2 hw, hlog] with y hy hly hyB
  obtain ⟨w, hwD, hyw⟩ := hDd.exists_dist_lt y (show 0 < s / 4 by positivity)
  have hwB : w ∈ ball o (3 * r / 2) := by
    rw [mem_ball] at hyB ⊢; have := dist_triangle w y o; rw [dist_comm w y] at this; linarith
  have hyw' : y ∈ ball w (s / 4) := by rw [mem_ball]; exact hyw
  have hb := hy ⟨w, hwD⟩ hwB hyw'
  have hy2 : y ∈ ball o (2 * r) := ball_subset_ball (by linarith) hyB
  have huy := hpos y hy2
  -- `u(w) ≤ C_PH u(y)`
  have hsub4 : closedBall w (2 * (2 * s)) ⊆ ball o (2 * r) := by
    intro x hx; rw [mem_closedBall] at hx; rw [mem_ball] at hwB ⊢
    have := dist_triangle x w o; linarith
  have hH := G.elliptic_harnack hPHI isOpen_ball hP hcu hpos (w := w) (ρ := 2 * s)
    (by positivity) (by linarith) hsub4
  have hwy : u w ≤ CPH * u y := hH w (mem_ball_self (by positivity)) y
    (by rw [mem_ball] at hyw' ⊢; linarith)
  have hΓu : Real.sqrt (G.Γ u y) ≤ 12 / s * KA * CPH ^ 2 * u y := by
    refine hb.trans ?_
    calc 12 / s * KA * (CPH * u w) ≤ 12 / s * KA * (CPH * (CPH * u y)) := by
          gcongr
      _ = 12 / s * KA * CPH ^ 2 * u y := by ring
  rw [hly hy2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq huy.le, div_le_iff₀ huy]
  refine hΓu.trans ?_
  -- `12/s ≤ 96 max(1,R₀/r₁)/r`
  have hmin : 12 / s ≤ 96 * max 1 (R0 / r1) / r := by
    rw [hs, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hr]
    rcases le_total r r1 with h | h
    · rw [min_eq_left h]; nlinarith [le_max_left 1 (R0 / r1)]
    · rw [min_eq_right h]
      have : R0 / r1 * r1 = R0 := by field_simp
      nlinarith [le_max_right 1 (R0 / r1)]
  have hfin : 12 / s * KA * CPH ^ 2 ≤ G.CCY c Cw CPH R0 r1 / r := by
    unfold CCY; rw [← he, ← hKA]
    calc 12 / s * KA * CPH ^ 2 ≤ 96 * max 1 (R0 / r1) / r * KA * CPH ^ 2 := by gcongr
      _ = 96 * CPH ^ 2 * KA * max 1 (R0 / r1) / r := by ring
  nlinarith [mul_le_mul_of_nonneg_right hfin huy.le]

variable [BorelSpace X]

/-- **Theorem C, (iii) ⇒ (ii)**: doubling and (wBE) up to `R₀` give `(P_{R₀})` and the
Cheng–Yau estimate `(CY_{R₀})` (doubling is common to (ii) and (iii)). -/
theorem iii_to_ii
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
    ∃ CP CCY : ℝ, PoincR0 G.μ G.Γ G.Floc R0 CP ∧ G.CY R0 CCY := by
  have hP := G.toLinkKernel.poincR0_iii hgeo hc hD hCw hwBE hR0
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI_at R0 c _ hR0 hc hD hP
  exact ⟨_, _, hP, G.cheng_yau hgeo hc hD hCw hwBE hR0 (by positivity) hCPH hPHI⟩

end CYKernel

end LiYau
