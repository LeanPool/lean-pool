/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIKernel

/-!
# Proposition `local-poisson`, Step 3: harmonic replacement (paper, Section 6.5, `sec:rev-ii`)

On `U_j = B(x, s_j)`, `s_j = r/2^j`, `h_j = f + G^{U_j}(Lf)` is harmonic with
`|h_j - f| ≤ K₁ s_j² M` (`K₁ = c³/c_n`, Step 1), and has a continuous version. Bounded
Cheng–Yau (Step 2) applied to `h_0` and to `h_i - h_{i-1}`, and the sublinearity of `√Γ`, give
`√Γ(h_j) ≤ K₂ = 4C(S + K₁r²M)/r + 20CK₁rM` on `U_{j+1}`, hence (Lemma `Lipschitz-calculus`(c)
and `lipschitz_along`) `|h_j(x) - h_j(y)| ≤ K₂ d(x,y)` when `\bar B(y, d(x,y)) ⊆ U_{j+1}`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

omit [ProperSpace X] in
/-- **Step 3 of Proposition `local-poisson`** (harmonic replacement). -/
theorem replacement {R0 c C cn : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hC : 0 ≤ C) (hCY : G.CY R0 C) (hcn : 0 < cn)
    (hndl : ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (G.μ (ball z s)).toReal ≤ G.p (s ^ 2) z w)
    (hcont : ∀ (U : Set X) (h : X → ℝ), IsOpen U → G.S.Poisson U h (fun _ => 0) →
      ∃ h' : X → ℝ, ContinuousOn h' U ∧ ∀ᵐ x ∂G.μ, x ∈ U → h x = h' x)
    {x : X} {r : ℝ} (hr : 0 < r) (hrc : r ≤ cn * R0) (hrR : 2 * r ≤ R0) {y0 : X}
    (hy0 : 2 * r ≤ dist x y0) {f g : X → ℝ} (hP : G.S.Poisson (ball x r) f g) {S M : ℝ}
    (hS : ∀ y ∈ ball x r, |f y| ≤ S) (hM : ∀ y ∈ ball x r, |g y| ≤ M) (j : ℕ) :
    ∃ h : X → ℝ, ContinuousOn h (ball x (r / 2 ^ j)) ∧
      (∀ᵐ y ∂G.μ, y ∈ ball x (r / 2 ^ j) → |h y - f y| ≤ c ^ 3 / cn * (r / 2 ^ j) ^ 2 * M) ∧
      ∀ y, closedBall y (dist x y) ⊆ ball x (r / 2 ^ j / 2) →
        |h x - h y| ≤ (4 * C * (S + c ^ 3 / cn * r ^ 2 * M) / r +
          20 * C * (c ^ 3 / cn) * r * M) * dist x y := by
  have := G.isOpenPosMeasure
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x (mem_ball_self hr))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_ball_self hr))
  set K1 := c ^ 3 / cn with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set s : ℕ → ℝ := fun i => r / 2 ^ i with hs
  have hs0 : ∀ i, 0 < s i := fun i => by positivity
  have hsr : ∀ i, s i ≤ r := fun i => div_le_self hr.le (one_le_pow₀ (by norm_num))
  have hss : ∀ i, s (i + 1) = s i / 2 := fun i => by rw [hs]; simp only [pow_succ]; field_simp
  have hs00 : s 0 = r := by rw [hs]; simp
  -- harmonic replacements
  have hrep : ∀ i : ℕ, ∃ h : X → ℝ, G.S.Poisson (ball x (s i)) h (fun _ => 0) ∧
      ContinuousOn h (ball x (s i)) ∧
      ∀ᵐ y ∂G.μ, y ∈ ball x (s i) → |h y - f y| ≤ K1 * s i ^ 2 * M := by
    intro i
    obtain ⟨z, hz⟩ := exists_at_dist x y0 (by linarith [hs0 i] : 0 ≤ 2 * s i)
      (by linarith [hsr i])
    have hkm := G.kill_mass hc hD hcn hndl (hs0 i) ((hsr i).trans hrc)
      (by linarith [hsr i]) hz
    have hθ : 1 - cn / c ^ 3 < 1 := by have : 0 < cn / c ^ 3 := by positivity
                                       linarith
    have hsub : ball x (s i) ⊆ ball x r := ball_subset_ball (hsr i)
    obtain ⟨h0, hP0, hb0⟩ := G.green x (s i) (s i ^ 2) (1 - cn / c ^ 3) (pow_pos (hs0 i) 2)
      hθ hkm f g M (G.Poisson_mono _ _ _ _ hP isOpen_ball hsub) (fun y hy => hM y (hsub hy))
    obtain ⟨h', hc', hae⟩ := hcont _ h0 isOpen_ball hP0
    classical
    let B := ball x (s i)
    let v := B.piecewise h' (fun _ => 0)
    have ev : EqOn v h' B := fun _ hz => piecewise_eq_of_mem _ _ _ hz
    have mv : Measurable v := hc'.measurable_piecewise continuousOn_const measurableSet_ball
    have av : ∀ᵐ y ∂G.μ, y ∈ B → h0 y = v y :=
      hae.mono fun y e hy => (e hy).trans (ev hy).symm
    refine ⟨v, PoissonScope.apply (G.Poisson_ae _ _ _ _ isOpen_ball hP0 av) mv, hc'.congr ev, ?_⟩
    filter_upwards [hb0, av] with y hy hy' hyB
    rw [← hy' hyB]
    refine (hy hyB).trans (le_of_eq ?_)
    rw [show 1 - (1 - cn / c ^ 3) = cn / c ^ 3 by ring, hK1, div_div_eq_mul_div]; ring
  choose H hHP hHc hHb using hrep
  -- bounds for `H 0`
  have hH0b : ∀ y ∈ ball x (2 * (r / 2)), |H 0 y| ≤ S + K1 * r ^ 2 * M := by
    rw [show 2 * (r / 2) = s 0 by rw [hs00]; ring]
    refine ae_le_on_open (μ := G.μ) isOpen_ball (hHc 0) ?_
    filter_upwards [hHb 0] with y hy hyB
    have h1 := hy hyB
    have h2 := hS y (by rw [hs00] at hyB; exact hyB)
    rw [hs00] at h1
    have := abs_sub_abs_le_abs_sub (H 0 y) (f y)
    linarith
  have hΓ0 := G.bounded_CY hCY (z := x) (s := r / 2) (by positivity) (by linarith)
    (by rw [show 2 * (r / 2) = s 0 by rw [hs00]; ring]; exact hHP 0)
    (by rw [show 2 * (r / 2) = s 0 by rw [hs00]; ring]; exact hHc 0) hH0b
  -- the differences
  set v : ℕ → X → ℝ := fun i y => H (i + 1) y - H i y with hv
  have hvΓ : ∀ i, ∀ᵐ y ∂G.μ, y ∈ ball x (s (i + 1) / 2) →
      Real.sqrt (G.Γ (v i) y) ≤ 20 * C * K1 * s (i + 1) * M := by
    intro i
    have e2 : 2 * (s (i + 1) / 2) = s (i + 1) := by ring
    have hsub : ball x (s (i + 1)) ⊆ ball x (s i) :=
      ball_subset_ball (by rw [hss]; linarith [hs0 i])
    have hPv : G.S.Poisson (ball x (s (i + 1))) (v i) (fun _ => 0) := by
      have h := G.Poisson_lin _ _ _ _ _ 1 (-1) (hHP (i + 1))
        (G.Poisson_mono _ _ _ _ (hHP i) isOpen_ball hsub)
      simp only [one_mul, mul_zero, add_zero, neg_one_mul, ← sub_eq_add_neg] at h
      exact h
    have hcv : ContinuousOn (v i) (ball x (s (i + 1))) :=
      (hHc (i + 1)).sub ((hHc i).mono hsub)
    have hvb : ∀ y ∈ ball x (s (i + 1)), |v i y| ≤ 5 * K1 * s (i + 1) ^ 2 * M := by
      refine ae_le_on_open (μ := G.μ) isOpen_ball hcv ?_
      filter_upwards [hHb (i + 1), hHb i] with y h1 h2 hyB
      have a1 := h1 hyB
      have a2 := h2 (hsub hyB)
      have e : s i = 2 * s (i + 1) := by rw [hss]; ring
      rw [e] at a2
      calc |v i y| = |(H (i + 1) y - f y) - (H i y - f y)| := by rw [hv]; ring_nf
        _ ≤ |H (i + 1) y - f y| + |H i y - f y| := abs_sub _ _
        _ ≤ K1 * s (i + 1) ^ 2 * M + K1 * (2 * s (i + 1)) ^ 2 * M := add_le_add a1 a2
        _ = 5 * K1 * s (i + 1) ^ 2 * M := by ring
    have hb := G.bounded_CY hCY (z := x) (s := s (i + 1) / 2) (by linarith [hs0 (i + 1)])
      (by linarith [hsr (i + 1)]) (by rw [e2]; exact hPv) (by rw [e2]; exact hcv)
      (by rw [e2]; exact hvb)
    filter_upwards [hb] with y hy hyB
    refine (hy hyB).trans (le_of_eq ?_)
    have := hs0 (i + 1); field_simp; ring
  -- telescoping and the gradient bound
  have hsum : ∀ j : ℕ, ∑ i ∈ Finset.range j, s (i + 1) = r - s j := by
    intro j; induction j with
    | zero => simp [hs00]
    | succ j ih => rw [Finset.sum_range_succ, ih, hss j]; ring
  set K2 := 4 * C * (S + K1 * r ^ 2 * M) / r + 20 * C * K1 * r * M with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hgrad : ∀ j : ℕ, ∀ᵐ y ∂G.μ, y ∈ ball x (s j / 2) →
      Real.sqrt (G.Γ (H j) y) ≤ 4 * C * (S + K1 * r ^ 2 * M) / r +
        20 * C * K1 * M * ∑ i ∈ Finset.range j, s (i + 1) := by
    intro j; induction j with
    | zero =>
      filter_upwards [hΓ0] with y hy hyB
      rw [hs00] at hyB
      refine (hy hyB).trans (le_of_eq ?_)
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      field_simp; ring
    | succ j ih =>
      have hHj : H (j + 1) = fun y => H j y + v j y := by funext y; rw [hv]; ring
      have hsub1 : ball x (s (j + 1)) ⊆ ball x (s j) :=
        ball_subset_ball (by rw [hss]; linarith [hs0 j])
      have hFH : G.Floc (ball x (s (j + 1))) (H j) :=
        G.Floc_mono hsub1 (PoissonScope.apply (G.Poisson_Floc _ _ _ (hHP j)) isOpen_ball)
      have hFv : G.Floc (ball x (s (j + 1))) (v j) := by
        have h := G.tk_lin 1 (-1) (PoissonScope.apply (G.Poisson_Floc _ _ _ (hHP (j
          + 1))) isOpen_ball) hFH
        have e : (fun z => (1 : ℝ) * H (j + 1) z + -1 * H j z) = v j := by
          funext z; rw [hv]; ring
        rwa [e] at h
      have h3' := G.tk_add_le isOpen_ball hFH hFv
      rw [ae_restrict_iff' measurableSet_ball] at h3'
      filter_upwards [ih, hvΓ j, h3'] with y h1 h2 h3 hyB
      have hyB' : y ∈ ball x (s j / 2) :=
        ball_subset_ball (by rw [hss]; linarith [hs0 j]) hyB
      have hyU : y ∈ ball x (s (j + 1)) :=
        ball_subset_ball (by linarith [hs0 (j + 1)]) hyB
      rw [hHj]
      refine (h3 hyU).trans ?_
      rw [Finset.sum_range_succ]
      have := h2 hyB
      have := h1 hyB'
      nlinarith
  refine ⟨H j, hHc j, hHb j, fun y hy => ?_⟩
  -- Lipschitz bound on `U_{j+1}`
  have hFl : G.Floc (ball x (s j / 2)) (H j) :=
    G.Floc_mono (ball_subset_ball (by linarith [hs0 j]))
      (PoissonScope.apply (G.Poisson_Floc _ _ _ (hHP j)) isOpen_ball)
  have hgj : ∀ᵐ y ∂G.μ.restrict (ball x (s j / 2)), G.Γ (H j) y ≤ (fun _ => K2 ^ 2) y := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hgrad j] with z hz hzB
    have h1 := hz hzB
    have h2 : 4 * C * (S + K1 * r ^ 2 * M) / r + 20 * C * K1 * M * ∑ i ∈ Finset.range j, s (i + 1)
        ≤ K2 := by
      rw [hsum j, hK2]
      have : 0 ≤ 20 * C * K1 * M * s j := by have := hs0 j; positivity
      nlinarith
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h2) 2
    rwa [Real.sq_sqrt (G.Γ_nonneg _ _)] at h3
  have hloc : ∀ z ∈ ball x (s j / 2), ∀ k : NNReal, K2 < k →
      ∃ V ∈ 𝓝 z, LipschitzOnWith k (H j) V := fun z hz k hk =>
    G.slope isOpen_ball ((hHc j).mono (ball_subset_ball (by linarith [hs0 j]))) hFl
      continuousOn_const hgj hz (by rw [Real.sqrt_sq hK20]; exact hk)
  exact lipschitz_along hK20 hloc x y hy

end IIKernel

end LiYau
