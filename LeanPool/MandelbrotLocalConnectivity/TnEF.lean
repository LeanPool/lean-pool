/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEG
public import LeanPool.MandelbrotLocalConnectivity.TnEI

/-! # Continuity of the straightening, VII: the linear family through two near pairs

Paper proof: `notes-review/TunCont-proof.md`, Lemma 6.1.
* `lip`: the inverse of a pair is Lipschitz on compact sets;
* `root_hol`: a small linear perturbation of a pair is a pair, and its fixed point near a given
  one with multiplier `≠ 1` is holomorphic in the parameter;
* `fam`: for `q n → p` this holds in `p + λ (q n - p)` for `|λ| < r n`, `r n → ∞`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE

variable {q : ℕ → ℂ → ℂ} {p g : ℂ → ℂ} {R ρ : ℝ} {w₀ : ℂ}

/-- the inverse of `p` is Lipschitz on compact sets -/
lemma Pair.lip (P : Pair p R ρ) {R' : ℝ} (hR : R' < R) :
    ∃ c > 0, ∀ w ∈ ball (0 : ℂ) R', ∀ w' ∈ ball (0 : ℂ) R', c * ‖w - w'‖ ≤ ‖p w - p w'‖ :=
  by
  obtain ⟨j, j1, j2⟩ := P.inv
  have ho := P.image_open isOpen_ball subset_rfl
  have hs : closedBall (0 : ℂ) R' ⊆ ball 0 R := closedBall_subset_ball hR
  have hK : IsCompact (p '' closedBall 0 R') :=
    (isCompact_closedBall _ _).image_of_continuousOn (P.diff.continuousOn.mono hs)
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := j) hK fun x hx =>
      by
      obtain ⟨L, t, ht, h1⟩ :=
        (((j1.contDiffOn ho).contDiffAt (ho.mem_nhds (image_mono hs hx))).of_le (n := 1)
            le_rfl).exists_lipschitzOnWith
      exact ⟨L, t, nhdsWithin_le_nhds ht, h1⟩
  refine ⟨((L : ℝ) + 1)⁻¹, by positivity, fun w hw w' hw' => ?_⟩
  have h1 :=
    hL.dist_le_mul _ (mem_image_of_mem p (ball_subset_closedBall hw)) _
      (mem_image_of_mem p (ball_subset_closedBall hw'))
  rw [j2 w (hs (ball_subset_closedBall hw)), j2 w' (hs (ball_subset_closedBall hw')),
    dist_eq_norm, dist_eq_norm] at h1
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (p w - p w')]

/-- a small function has a small derivative on a smaller disk -/
lemma small_deriv {κ R' : ℝ} (hR : R' < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ κ) :
    ∀ w ∈ ball (0 : ℂ) R', ‖deriv g w‖ ≤ κ / ((R - R') / 2) := fun w hw =>
  by
  have h1 : closedBall w ((R - R') / 2) ⊆ ball 0 R :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.1 hw])
  exact
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
      ((hg.mono h1).diffContOnCl_ball subset_rfl) fun z hz =>
      hb z (h1 (sphere_subset_closedBall hz))

/-- small perturbations of a pair -/
lemma Pair.pert (P : Pair p R ρ) {R' ρ' : ℝ} (hR1 : 1 < R') (hR : R' < R) (hρ : ρ < ρ')
    (hρ1 : ρ' < 1) :
    ∃ κ₀ > 0,
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 R) →
          (∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ κ₀) → Pair (fun w => p w + g w) R' ρ' :=
  by
  obtain ⟨c, hc, hl⟩ := P.lip hR
  have hR2 : 0 < (R - R') / 2 := by linarith
  refine
    ⟨min (ρ' - ρ) (c / 2 * ((R - R') / 2)), lt_min (by linarith) (by positivity),
      fun g hg hb => ?_⟩
  have hs : ball (0 : ℂ) R' ⊆ ball 0 R := ball_subset_ball hR.le
  refine ⟨hR1, hρ1, (P.diff.add hg).mono hs, fun w hw w' hw' e => ?_, fun w hw => ?_⟩
  · have h1 :=
      Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := ball (0 : ℂ) R') (C := c / 2)
        (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (hs hz)))
        (fun z hz =>
          (small_deriv hR hg hb z hz).trans
            (by rw [div_le_iff₀ hR2]; exact min_le_right _ _))
        (convex_ball _ _) hw' hw
    have h2 : p w - p w' = -(g w - g w') := by linear_combination e
    have h3 := hl w hw w' hw'
    rw [h2, norm_neg] at h3
    have h4 : ‖w - w'‖ = 0 := by nlinarith [norm_nonneg (w - w')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  · refine (norm_add_le _ _).trans ?_
    linarith [P.bd w (hs hw), (hb w (hs hw)).trans (min_le_left _ _)]

/-- **the fixed point is holomorphic in the parameter** -/
theorem root_hol (P : Pair p R ρ) (hw : ‖w₀‖ < 1) (e : p w₀ = w₀ ^ 2) (hd : deriv p w₀ ≠ 2 * w₀)
    : ∃ κ₀ > 0, ∃ C : ℝ, ∀ (g : ℂ → ℂ) (r κ : ℝ), DifferentiableOn ℂ g (ball 0 R)
    → 0 ≤ κ → κ ≤ κ₀ → (∀ l ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) R, ‖l * g w‖ ≤ κ) →
    ∃ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 r) ∧ (0 < r → β 0 = w₀) ∧ ∀ l ∈ ball (0 : ℂ) r,
        β l ∈ ball (0 : ℂ) 1 ∧ p (β l) + l * g (β l) = β l ^ 2 ∧ ‖β l - w₀‖ ≤ C * κ := by
  set A := deriv p w₀ - 2 * w₀ with hA
  have hA0 : A ≠ 0 := sub_ne_zero.2 hd
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hR := P.one_lt
  have hwR : w₀ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hw.trans hR)
  -- the radius
  have hcont : ContinuousAt (fun w => deriv p w - 2 * w - A) w₀ := by
    have h1 : ContinuousAt (deriv p) w₀ := ((P.diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hwR)).continuousAt
    exact (h1.sub (by fun_prop)).sub continuousAt_const
  have h1 : ∀ᶠ w in 𝓝 w₀, ‖deriv p w - 2 * w - A‖ < ‖A‖ / 4 ∧ w ∈ ball (0 : ℂ) 1 := by
    refine (hcont.norm.eventually_lt_const ?_).and (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
    simp only [hA, sub_self, norm_zero]; positivity
  obtain ⟨s, hs, hsb⟩ := nhds_basis_closedBall.eventually_iff.1 h1
  have hR2 : 0 < (R - 1) / 2 := by linarith
  refine ⟨min (‖A‖ / 4 * ((R - 1) / 2)) (s * ‖A‖ / 2), by positivity, 2 / ‖A‖, fun g r κ hg hκ0 hκ
      hb => ?_⟩
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  set Φ : ℂ → ℂ → ℂ := fun l w => w - (p w + l * g w - w ^ 2) / A with hΦ
  -- the contraction
  have hlip : ∀ l ∈ ball (0 : ℂ) r, ∀ w ∈ closedBall w₀ s, ∀ w' ∈ closedBall w₀ s,
      ‖Φ l w - Φ l w'‖ ≤ 1 / 2 * ‖w - w'‖ := fun l hl w hw w' hw' => by
    have hgl : DifferentiableOn ℂ (fun w => l * g w) (ball 0 R) := hg.const_mul l
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Φ l) (f' := fun w => 1 -
        (deriv p w + deriv (fun w => l * g w) w - 2 * w) / A) (s := closedBall w₀ s)
        (fun z hz => ?_) (fun z hz => ?_) (convex_closedBall _ _) hw' hw
    · have hz1 := isOpen_ball.mem_nhds (h1R (hsb hz).2)
      have h3 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact ((hasDerivAt_id z).sub ((((P.diff.differentiableAt hz1).hasDerivAt.add
          (hgl.differentiableAt hz1).hasDerivAt).sub h3).div_const A)).hasDerivWithinAt
    · have e1 : 1 - (deriv p z + deriv (fun w => l * g w) z - 2 * z) / A = -((deriv p z - 2 * z -
        A) + deriv (fun w => l * g w) z) / A := by field_simp; ring
      rw [e1, norm_div, norm_neg, div_le_iff₀ hAn]
      have h4 := small_deriv hR hgl (hb l hl) z (hsb hz).2
      have h5 : κ / ((R - 1) / 2) ≤ ‖A‖ / 4 := by rw [div_le_iff₀ hR2]; exact hκ.trans (min_le_left
        _ _)
      refine (norm_add_le _ _).trans ?_
      linarith [(hsb hz).1]
  have hstart : ∀ l ∈ ball (0 : ℂ) r, ‖Φ l w₀ - w₀‖ ≤ κ / ‖A‖ := fun l hl => by
    have e1 : Φ l w₀ - w₀ = -(l * g w₀) / A := by simp only [hΦ]; rw [e]; ring
    rw [e1, norm_div, norm_neg]; exact div_le_div_of_nonneg_right (hb l hl w₀ hwR) hAn.le
  set C := 2 / ‖A‖ * κ with hC
  have hC2 : C / 2 = κ / ‖A‖ := by rw [hC]; ring
  have hC0 : 0 ≤ C := by positivity
  have hCs : C ≤ s := by
    rw [hC, div_mul_eq_mul_div, div_le_iff₀ hAn]
    linarith [hκ.trans (min_le_right _ _)]
  -- the iterates
  set W : ℕ → ℂ → ℂ := fun n l => (Φ l)^[n] w₀ with hW
  have hWs : ∀ n l, W (n + 1) l = Φ l (W n l) := fun n l => Function.iterate_succ_apply' _ _ _
  have hWb : ∀ l ∈ ball (0 : ℂ) r, ∀ n, W n l ∈ closedBall w₀ s := fun l hl n => by
    induction n with
    | zero => exact mem_closedBall_self hs.le
    | succ n ih =>
      rw [mem_closedBall_iff_norm, hWs]
      have h4 := hlip l hl _ ih _ (mem_closedBall_self hs.le)
      have h5 := norm_add_le (Φ l (W n l) - Φ l w₀) (Φ l w₀ - w₀)
      rw [sub_add_sub_cancel] at h5
      have := mem_closedBall_iff_norm.1 ih
      linarith [hstart l hl]
  have hWd : ∀ l ∈ ball (0 : ℂ) r, ∀ n, dist (W n l) (W (n + 1) l) ≤ C / 2 / 2 ^ n :=
      fun l hl n => by
    induction n with
    | zero => rw [pow_zero, div_one, hC2, dist_comm, dist_eq_norm]; exact hstart l hl
    | succ n ih =>
      rw [hWs (n + 1), hWs n, dist_eq_norm]
      rw [hWs n] at ih
      refine (hlip l hl _ (hWb l hl n) _ (by rw [← hWs]; exact hWb l hl _)).trans ?_
      rw [← dist_eq_norm, pow_succ, ← div_div]
      linarith
  have hWh : ∀ n, DifferentiableOn ℂ (W n) (ball 0 r) := fun n => by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have h4 : MapsTo (W n) (ball 0 r) (ball 0 R) := fun l hl => h1R (hsb (hWb l hl n)).2
      refine DifferentiableOn.congr ?_ fun l _ => hWs n l
      exact ih.sub ((((P.diff.comp ih h4).add (differentiableOn_id.mul (hg.comp ih h4))).sub
          (ih.pow 2)).div_const _)
  have hlim : ∀ l, ∃ b, l ∈ ball (0 : ℂ) r → Tendsto (fun n => W n l) atTop (𝓝 b) := fun l => by
    by_cases hl : l ∈ ball (0 : ℂ) r
    · obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hWd l hl));
        exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose β hβ using hlim
  have hu : TendstoUniformlyOn W β atTop (ball 0 r) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h4 : Tendsto (fun n : ℕ => C / 2 ^ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [h4.eventually_lt_const hε] with n hn l hl
    rw [dist_comm]; exact (dist_le_of_le_geometric_two_of_tendsto (hWd l hl) (hβ l hl)
        n).trans_lt hn
  refine ⟨β, hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hWh) isOpen_ball,
      fun hr => ?_, fun l hl => ?_⟩
  · refine tendsto_nhds_unique (hβ 0 (mem_ball_self hr)) (tendsto_const_nhds.congr fun n => ?_)
    exact (Function.iterate_fixed (by simp only [hΦ]; rw [e]; simp) n).symm
  · have h4 : β l ∈ closedBall w₀ s := isClosed_closedBall.mem_of_tendsto (hβ l hl)
      (Eventually.of_forall (hWb l hl))
    have h5 := (hsb h4).2
    refine ⟨h5, ?_, ?_⟩
    · have h6 : Tendsto (fun n => W (n + 1) l) atTop (𝓝 (Φ l (β l))) := by
        have h7 : ContinuousAt (Φ l) (β l) := by
          have n1 := isOpen_ball.mem_nhds (h1R h5)
          exact continuousAt_id.sub ((((P.diff.continuousOn.continuousAt n1).add
              (continuousAt_const.mul (hg.continuousOn.continuousAt n1))).sub (by
              fun_prop)).div_const _)
        exact (h7.tendsto.comp (hβ l hl)).congr fun n => (hWs n l).symm
      have h8 := tendsto_nhds_unique h6 ((hβ l hl).comp (tendsto_add_atTop_nat 1))
      simp only [hΦ] at h8
      have h9 : (p (β l) + l * g (β l) - β l ^ 2) / A = 0 := sub_eq_self.1 h8
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 h9).resolve_right hA0)
    · have := dist_le_of_le_geometric_two_of_tendsto₀ (hWd l hl) (hβ l hl)
      rwa [dist_comm, dist_eq_norm] at this

/-- **the linear family through `p` and `q n`, on disks of radius tending to infinity** -/
theorem fam (hq : ∀ n, Pair (q n) R ρ) (hp : Pair p R ρ) (hv : Cv q p R) (hw : ‖w₀‖ < 1)
    (e : p w₀ = w₀ ^ 2) (hd : deriv p w₀ ≠ 2 * w₀) :
    ∃ (r : ℕ → ℝ) (β : ℕ → ℂ → ℂ), Tendsto r atTop atTop ∧
      (∀ᶠ n in atTop, (∀ l ∈ ball (0 : ℂ) (r n), Pair (Li p (q n) l) ((1 + R) / 2) ((1 + ρ) / 2)
          ∧ β n l ∈ ball (0 : ℂ) 1 ∧ Li p (q n) l (β n l) = β n l ^ 2) ∧ DifferentiableOn ℂ (β n)
          (ball 0 (r n)) ∧ β n 0 = w₀) ∧
      ∀ (σ : ℕ → ℕ) (l : ℕ → ℂ), StrictMono σ → (∀ m, l m ∈ ball (0 : ℂ) (r (σ m)))
          → Cv (fun m => Li p (q (σ m)) (l m)) p ((1 + R) / 2) ∧ Tendsto (fun m => β (σ m) (l m))
          atTop (𝓝 w₀) := by
  have r1 := hp.one_lt; have r2 := hp.lt_one
  obtain ⟨κ₁, k1, H₁⟩ := hp.pert (R' := (1 + R) / 2) (ρ' := (1 + ρ) / 2) (by linarith)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨κ₂, k2, C, H₂⟩ := root_hol hp hw e hd
  -- the distances
  obtain ⟨d, d1, d2⟩ := pick (α := ℝ) (G := fun n e => 0 < e ∧ ∀ w ∈ ball (0 : ℂ) R,
      ‖q n w - p w‖ ≤ e) (d := fun e ε => e ≤ ε) (fun _ _ _ h h' => h'.trans h) fun ε hε => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hv ε hε] with n hn
    exact ⟨ε, ⟨hε, fun w hw => by rw [← dist_eq_norm, dist_comm]; exact (hn w hw).le⟩, le_rfl⟩
  have hd0 : Tendsto d atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, d1.mono fun n hn => hn.1⟩
    filter_upwards [d1, d2 (ε / 2) (half_pos hε)] with n h1 h2
    rw [Real.dist_0_eq_abs, abs_of_pos h1.1]; linarith
  have hs0 : Tendsto (fun n => Real.sqrt (d n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, d1.mono fun n hn => Real.sqrt_pos.2 hn.1⟩
    have := (Real.continuous_sqrt.tendsto 0).comp (hd0.mono_right nhdsWithin_le_nhds)
    rwa [Real.sqrt_zero] at this
  have hs1 := hs0.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  set r : ℕ → ℝ := fun n => (Real.sqrt (d n))⁻¹ with hr
  have hr1 : Tendsto r atTop atTop := tendsto_inv_nhdsGT_zero.comp hs0
  have hgd : ∀ n, DifferentiableOn ℂ (fun w => q n w - p w) (ball 0 R) := fun n => (hq n).diff.sub
      hp.diff
  have hsm : ∀ᶠ n in atTop, ∀ l ∈ ball (0 : ℂ) (r n), ∀ w ∈ ball (0 : ℂ) R, ‖l * (q n w - p w)‖ ≤
      Real.sqrt (d n) := by
    filter_upwards [d1] with n hn l hl w hw
    have h1 := Real.sqrt_pos.2 hn.1
    rw [norm_mul]
    refine (mul_le_mul (mem_ball_zero_iff.1 hl).le (hn.2 w hw) (norm_nonneg _) (inv_pos.2
        h1).le).trans (le_of_eq ?_)
    rw [inv_mul_eq_div, div_eq_iff h1.ne', Real.mul_self_sqrt hn.1.le]
  have hβ : ∀ n, ∃ β : ℂ → ℂ, (∀ l ∈ ball (0 : ℂ) (r n), ∀ w ∈ ball (0 : ℂ) R, ‖l * (q n w - p w)‖
      ≤ Real.sqrt (d n)) → Real.sqrt (d n) ≤ κ₂ → DifferentiableOn ℂ β (ball 0 (r n))
      ∧ (0 < r n → β 0 = w₀) ∧
      ∀ l ∈ ball (0 : ℂ) (r n), β l ∈ ball (0 : ℂ) 1 ∧ Li p (q n) l (β l) = β l ^ 2 ∧ ‖β l - w₀‖ ≤
          C * Real.sqrt (d n) := fun n => by
    by_cases h : (∀ l ∈ ball (0 : ℂ) (r n), ∀ w ∈ ball (0 : ℂ) R, ‖l * (q n w - p w)‖ ≤ Real.sqrt
        (d n)) ∧ Real.sqrt (d n) ≤ κ₂
    · obtain ⟨β, hβ⟩ := H₂ _ (r n) _ (hgd n) (Real.sqrt_nonneg _) h.2 h.1
      exact ⟨β, fun _ _ => hβ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose β hβ using hβ
  have hev : ∀ᶠ n in atTop, (∀ l ∈ ball (0 : ℂ) (r n), ∀ w ∈ ball (0 : ℂ) R, ‖l * (q n w - p w)‖ ≤
      Real.sqrt (d n)) ∧ Real.sqrt (d n) ≤ κ₁ ∧ Real.sqrt (d n) ≤ κ₂ := by
    filter_upwards [hsm, hs1.eventually_lt_const k1, hs1.eventually_lt_const k2] with n h1 h2 h3
        using ⟨h1, h2.le, h3.le⟩
  refine ⟨r, β, hr1, ?_, fun σ l hσ hl => ⟨?_, ?_⟩⟩
  · filter_upwards [hev, d1] with n ⟨h1, h2, h3⟩ hn
    obtain ⟨b1, b2, b3⟩ := hβ n h1 h3
    exact ⟨fun l hl => ⟨H₁ (fun w => l * (q n w - p w)) ((hgd n).const_mul l) fun w hw => (h1 l hl
        w hw).trans h2, (b3 l hl).1, (b3 l hl).2.1⟩, b1, b2 (inv_pos.2 (Real.sqrt_pos.2 hn.1))⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hσ.tendsto_atTop.eventually hsm, hσ.tendsto_atTop.eventually
        (hs1.eventually_lt_const hε)] with m h1 h2 w hw
    rw [dist_comm, dist_eq_norm, Li, add_sub_cancel_left]
    exact (h1 _ (hl m) w (ball_subset_ball (by linarith) hw)).trans_lt h2
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ ((hs1.comp hσ.tendsto_atTop).const_mul C |>.trans (by rw [mul_zero])))
    filter_upwards [hσ.tendsto_atTop.eventually hev] with m ⟨h1, h2, h3⟩
    exact ((hβ _ h1 h3).2.2 _ (hl m)).2.2

end MLC.TnE
