/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Harnack

/-!
# Harnack implies Li–Yau (paper, Lemma `Harnack-form`, (2) ⇒ (1))
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

section Backward

/-- An algebraic identity used for the optimal choice of the time step. -/
lemma harnack_alg (K s δ d : ℝ) (hs : 0 < s) (hδ : 0 < δ) (hd : 0 < d) (hK : K = s ^ 2) :
    K * (δ / (2 * s) * d) / δ + δ * d ^ 2 / (4 * (δ / (2 * s) * d)) = s * d := by
  subst hK; field_simp; ring

variable {A Λ δ a b : ℝ} (f f' : ℝ → X → ℝ)

omit [MeasurableSpace X] in
/-- Step 1: the Harnack inequality at a fixed point forces `q ≥ 0`. -/
lemma q_nonneg_of_harnack (hδ : 0 < δ) (ha : 0 ≤ a)
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hH : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t → ∀ x y : X,
      f s x ≤ f t y + harnackGap A Λ δ s t (dist x y))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) : 0 ≤ δ * f' t x + Λ + A / t := by
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  set g : ℝ → ℝ := fun h => f (t + h) x + A / δ * (Real.log (t + h) - Real.log t)
    + Λ * h / δ - f t x with hg
  set g' : ℝ := f' t x + A / δ * t⁻¹ + Λ / δ with hg'
  have hgd : HasDerivAt g g' 0 := by
    have h1 : HasDerivAt (fun h => f (t + h) x) (f' t x) 0 := by
      have h0 : HasDerivAt (fun s => f s x) (f' t x) (t + 0) := by simpa using hderiv t ht x
      exact h0.comp_const_add t 0
    have h2 : HasDerivAt (fun h : ℝ => A / δ * (Real.log (t + h) - Real.log t))
        (A / δ * t⁻¹) 0 := by
      have hl : HasDerivAt (fun h : ℝ => Real.log (t + h)) (t + 0)⁻¹ 0 :=
        ((Real.hasDerivAt_log (by simpa using ne_of_gt ht0)).comp_const_add t 0)
      simpa using (hl.sub_const (Real.log t)).const_mul (A / δ)
    have h3 : HasDerivAt (fun h : ℝ => Λ * h / δ) (Λ / δ) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul Λ).div_const δ
    exact ((h1.add h2).add h3).sub_const (f t x)
  have hg0 : g 0 = 0 := by simp [hg]
  have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ slope g 0 h := by
    have hIoo : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 (b - t) := Ioo_mem_nhdsGT (by linarith [ht.2])
    filter_upwards [hIoo] with h hh
    have hth : t + h ∈ Ioo a b := ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have := hH t ht (t + h) hth (by linarith [hh.1]) x x
    simp only [harnackGap, dist_self] at this
    rw [Real.log_div (by linarith [hh.1]) (ne_of_gt ht0)] at this
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    apply div_nonneg _ hh.1.le
    simp only [hg]
    have e1 : Λ * (t + h - t) / δ = Λ * h / δ := by ring
    have e2 : δ * (0:ℝ) ^ 2 / (4 * (t + h - t)) = 0 := by simp
    rw [e1, e2] at this
    linarith
  have hlim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 g') :=
    hgd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun h hh => ne_of_gt hh))
  have hg'nn : 0 ≤ g' := ge_of_tendsto hlim hev
  have : δ * g' = δ * f' t x + Λ + A / t := by
    simp only [hg']; field_simp; ring
  rw [← this]
  exact mul_nonneg hδ.le hg'nn

variable [OpensMeasurableSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Step 2: local Lipschitz bound. For `t ∈ I`, `x ∈ X` and `ε > 0` there is a ball around `x`
on which `f t` is `√(q t x + ε)`-Lipschitz and `q t · ≥ q t x - ε`. -/
lemma local_lipschitz_of_harnack (hδ : 0 < δ) (ha : 0 ≤ a)
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hH : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t → ∀ x y : X,
      f s x ≤ f t y + harnackGap A Λ δ s t (dist x y))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, LipschitzOnWith ⟨Real.sqrt (δ * f' t x + Λ + A / t + ε),
        Real.sqrt_nonneg _⟩ (f t) (ball x ρ) ∧
      ∀ w ∈ ball x ρ, δ * f' t x + Λ + A / t ≤ δ * f' t w + Λ + A / t + ε := by
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  set Q : ℝ × X → ℝ := fun p => δ * f' p.1 p.2 + Λ + A / p.1 with hQ
  have hQc : ContinuousAt Q (t, x) := by
    have h1 := continuousAt_of_mem f' hf' ht x
    have h2 : ContinuousAt (fun p : ℝ × X => A / p.1) (t, x) :=
      continuousAt_const.div continuous_fst.continuousAt (ne_of_gt ht0)
    exact ((continuousAt_const.mul h1).add continuousAt_const).add h2
  obtain ⟨η, hη, hηQ⟩ := Metric.continuousAt_iff.mp hQc ε hε
  have hq0 : 0 ≤ Q (t, x) := q_nonneg_of_harnack f f' hδ ha hderiv hH ht x
  set K := Q (t, x) + ε with hK
  have hKpos : 0 < K := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  set k := δ / (2 * Real.sqrt K) with hk
  have hkpos : 0 < k := by positivity
  set τ := min (η / 2) ((b - t) / 2) with hτ
  have hτpos : 0 < τ := lt_min (by linarith) (by linarith [ht.2])
  set ρ := min (η / 2) (τ / (2 * k)) with hρ
  have hρpos : 0 < ρ := lt_min (by linarith) (by positivity)
  refine ⟨ρ, hρpos, ?_, ?_⟩
  · -- the Lipschitz bound
    have hone : ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, f t y - f t z ≤ Real.sqrt K * dist y z := by
      intro y hy z hz
      rcases eq_or_ne y z with rfl | hyz
      · simp
      set d := dist y z with hd
      have hdpos : 0 < d := dist_pos.mpr hyz
      have hd2 : d < 2 * ρ := by
        calc d ≤ dist y x + dist x z := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add (mem_ball.mp hy) (by rw [dist_comm]; exact mem_ball.mp hz)
          _ = 2 * ρ := by ring
      set h := k * d with hh
      have hhpos : 0 < h := mul_pos hkpos hdpos
      have hhτ : h < τ := by
        have : 2 * ρ ≤ τ / k := by
          have := min_le_right (η / 2) (τ / (2 * k))
          calc 2 * ρ ≤ 2 * (τ / (2 * k)) := by linarith
            _ = τ / k := by field_simp
        calc h = k * d := rfl
          _ < k * (τ / k) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hd2 this) hkpos
          _ = τ := by field_simp
      have hth : t + h ∈ Ioo a b :=
        ⟨by linarith [ht.1], by linarith [min_le_right (η / 2) ((b - t) / 2), ht.2]⟩
      have hH1 := hH t ht (t + h) hth (by linarith) y z
      simp only [harnackGap] at hH1
      rw [Real.log_div (by linarith) (ne_of_gt ht0)] at hH1
      -- mean value theorem for ψ(r) = δ f r z + Λ r + A log r - K r on [t, t+h]
      have hzx : dist z x < η := lt_of_lt_of_le (mem_ball.mp hz)
        (le_trans (min_le_left _ _) (by linarith))
      have hsub : Icc t (t + h) ⊆ Ioo a b := fun c hc =>
        ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hth.2⟩
      have hψd : ∀ c ∈ Icc t (t + h), HasDerivAt
          (fun r => δ * f r z + Λ * r + A * Real.log r - K * r)
          (δ * f' c z + Λ + A * c⁻¹ - K) c := by
        intro c hc
        have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le ht0 hc.1)
        have := ((((hderiv c (hsub hc) z).const_mul δ).add
          ((hasDerivAt_id' c).const_mul Λ)).add ((Real.hasDerivAt_log hc0).const_mul A)).sub
          ((hasDerivAt_id' c).const_mul K)
        exact this.congr_deriv (by ring)
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
        (fun r => δ * f r z + Λ * r + A * Real.log r - K * r)
        (fun c => δ * f' c z + Λ + A * c⁻¹ - K) (by linarith : t < t + h)
        (fun c hc => (hψd c hc).continuousAt.continuousWithinAt)
        (fun c hc => hψd c (Ioo_subset_Icc_self hc))
      have hcQ : Q (c, z) ≤ K := by
        have hdist : dist (c, z) (t, x) < η := by
          rw [Prod.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hc.1])]
          refine max_lt ?_ hzx
          linarith [hc.2, min_le_left (η / 2) ((b - t) / 2)]
        have := hηQ hdist
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).2]
      have hψle : δ * f' c z + Λ + A * c⁻¹ - K ≤ 0 := by
        have : Q (c, z) = δ * f' c z + Λ + A * c⁻¹ := by simp [hQ, div_eq_mul_inv]
        linarith
      rw [hcd, div_le_iff₀ (by linarith : (0:ℝ) < t + h - t), zero_mul] at hψle
      -- combine
      have hfin : f t y - f t z ≤ K * h / δ + δ * d ^ 2 / (4 * h) := by
        have e1 : A / δ * (Real.log (t + h) - Real.log t) + Λ * (t + h - t) / δ
            + (f (t + h) z - f t z) ≤ K * h / δ := by
          rw [le_div_iff₀ hδ]
          have : (A / δ * (Real.log (t + h) - Real.log t) + Λ * (t + h - t) / δ
              + (f (t + h) z - f t z)) * δ
              = δ * f (t + h) z + Λ * (t + h) + A * Real.log (t + h) - K * (t + h)
                - (δ * f t z + Λ * t + A * Real.log t - K * t) + K * h := by
            field_simp; ring
          rw [this]; linarith
        have e2 : δ * dist y z ^ 2 / (4 * (t + h - t)) = δ * d ^ 2 / (4 * h) := by
          rw [← hd, add_sub_cancel_left]
        linarith [hH1, e1, e2]
      have hval : K * h / δ + δ * d ^ 2 / (4 * h) = Real.sqrt K * d := by
        have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
        rw [hh, hk]
        exact harnack_alg K (Real.sqrt K) δ d hsK hδ hdpos hsq.symm
      linarith
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    change |f t y - f t z| ≤ Real.sqrt K * dist y z
    rw [abs_le]
    have h1 := hone y hy z hz
    have h2 := hone z hz y hy
    rw [dist_comm] at h2
    exact ⟨by linarith, h1⟩
  · intro w hw
    have hdist : dist (t, w) (t, x) < η := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hη (lt_of_lt_of_le (mem_ball.mp hw) (le_trans (min_le_left _ _) (by linarith)))
    have := hηQ hdist
    rw [Real.dist_eq] at this
    simp only [hQ] at this
    linarith [(abs_lt.mp this).1]

variable [SecondCountableTopology X] (E : EnergyStructure X)

/-- Harnack implies the slice Li–Yau inequality (paper, Lemma `Harnack-form`, (2) ⇒ (1)). -/
theorem LY_of_harnack (hδ : 0 < δ) (ha : 0 ≤ a)
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hH : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t → ∀ x y : X,
      f s x ≤ f t y + harnackGap A Λ δ s t (dist x y))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    E.Floc univ (f t) ∧ ∀ᵐ y ∂E.μ, E.Γ (f t) y ≤ δ * f' t y + Λ + A / t := by
  set q : X → ℝ := fun w => δ * f' t w + Λ + A / t with hq
  -- for each ε > 0, a cover by balls
  have hcover : ∀ ε > 0, E.Floc univ (f t) ∧ ∀ᵐ y ∂E.μ, E.Γ (f t) y ≤ q y + 2 * ε := by
    intro ε hε
    have hloc := fun x => local_lipschitz_of_harnack f f' hδ ha hf' hderiv hH ht x hε
    choose ρ hρ hL hq' using hloc
    have hU : ∀ x, IsOpen (ball x (ρ x)) := fun x => isOpen_ball
    have hunion : (⋃ x, ball x (ρ x)) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_ball_self (hρ x)⟩
    have hball : ∀ x, E.Floc (ball x (ρ x)) (f t) ∧
        ∀ᵐ y ∂E.μ.restrict (ball x (ρ x)), E.Γ (f t) y ≤ q y + 2 * ε := by
      intro x
      obtain ⟨hF, hae⟩ := E.lipschitz (hU x) (hL x)
      refine ⟨hF, ?_⟩
      filter_upwards [hae, ae_restrict_mem (hU x).measurableSet] with y hy hyB
      have hs : ((⟨Real.sqrt (δ * f' t x + Λ + A / t + ε), Real.sqrt_nonneg _⟩ : NNReal) : ℝ) ^ 2
          = δ * f' t x + Λ + A / t + ε := by
        simp only
        exact Real.sq_sqrt (by
          have := q_nonneg_of_harnack f f' hδ ha hderiv hH ht x
          linarith)
      replace hy := hy.trans_eq hs
      have := hq' x y hyB
      simp only [hq]
      linarith
    refine ⟨?_, ?_⟩
    · have := E.Floc_sUnion (S := range fun x => ball x (ρ x))
        (by rintro U ⟨x, rfl⟩; exact hU x) (by rintro U ⟨x, rfl⟩; exact (hball x).1)
      rwa [sUnion_range, hunion] at this
    · obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => ball x (ρ x)) hU
      have : ∀ᵐ y ∂E.μ.restrict (⋃ x ∈ T, ball x (ρ x)), E.Γ (f t) y ≤ q y + 2 * ε :=
        (ae_restrict_biUnion_iff _ hTc _).mpr fun x _ => (hball x).2
      rwa [hT, hunion, Measure.restrict_univ] at this
  refine ⟨(hcover 1 one_pos).1, ?_⟩
  have hall : ∀ᵐ y ∂E.μ, ∀ n : ℕ, E.Γ (f t) y ≤ q y + 2 * (1 / ((n:ℝ) + 1)) :=
    ae_all_iff.mpr fun n => (hcover _ Nat.one_div_pos_of_nat).2
  filter_upwards [hall] with y hy
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < (E.Γ (f t) y - q y) / 2)
  have := hy n
  simp only [hq] at hlt this
  linarith

end Backward

end LiYau
