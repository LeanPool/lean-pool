/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardUniformStart
public import LeanPool.SchrodingerPoissonConvergence.ChoquardDependence

/-! # Transverse first exits and selection of a decreasing shot -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Metric
open scoped Topology
noncomputable section

/-- The maximal shot selected by the regular origin data. -/
abbrev initializedShot (a t₀ : ℝ) :=
  choquardMaximal (choquardLogOrigin a t₀) t₀

/-- The reachable time interval of the initialized maximal shot. -/
abbrev initializedDomain (a t₀ : ℝ) :=
  choquardReachable (choquardLogOrigin a t₀) t₀

/-- After the first zero, matter is negative and the profile has been
    decreasing all the way to the witness time. -/
def choquardZeroExit (a t₀ : ℝ) : Prop :=
  ∃ T ∈ initializedDomain a t₀, (initializedShot a t₀ T).2.1 < 0 ∧
    ∀ s ≤ T, (initializedShot a t₀ s).2.2.1 < 0

/-- After the first turn, the rate is positive and the matter has stayed
    positive all the way to the witness time. -/
def choquardTurnExit (a t₀ : ℝ) : Prop :=
  ∃ T ∈ initializedDomain a t₀, 0 < (initializedShot a t₀ T).2.2.1 ∧
    ∀ s ≤ T, 0 < (initializedShot a t₀ s).2.1

theorem choquard_exit_exclusive (a t₀ : ℝ) :
    choquardZeroExit a t₀ → choquardTurnExit a t₀ → False := by
  rintro ⟨r, _, hr, hp⟩ ⟨s, _, hs, hu⟩
  rcases le_total r s with h | h
  · exact (not_lt_of_ge (hu r h).le) hr
  · exact (not_lt_of_ge (hp s h).le) hs

private theorem matter_log_rate {a t₀ t : ℝ} (ht : t ∈ initializedDomain a t₀) :
    HasDerivAt (fun s => (initializedShot a t₀ s).2.1) (initializedShot a t₀ t).2.2.1 t := by
  let z := initializedShot a t₀ t
  let L : ChoquardState →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))
  have h := L.hasFDerivAt.comp_hasDerivAt t (choquard_maximal_solves ht)
  change HasDerivAt (fun s => (initializedShot a t₀ s).2.1) (choquardField z).2.1 t at h
  have heq : (choquardField z).2.1 = z.2.2.1 := by rcases z with ⟨r, u, p, w, q⟩; rfl
  exact heq ▸ h

private theorem rate_log_deriv {a t₀ t : ℝ} (ht : t ∈ initializedDomain a t₀) :
    let z := initializedShot a t₀ t
    HasDerivAt (fun s => (initializedShot a t₀ s).2.2.1)
      (z.1 ^ 2 * (z.2.2.2.1 - 1) * z.2.1 - z.2.2.1) t := by
  let z := initializedShot a t₀ t
  let L : ChoquardState →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)))
  have h := L.hasFDerivAt.comp_hasDerivAt t (choquard_maximal_solves ht)
  change HasDerivAt (fun s => (initializedShot a t₀ s).2.2.1) (choquardField z).2.2.1 t at h
  have heq : (choquardField z).2.2.1 = z.1 ^ 2 * (z.2.2.2.1 - 1) * z.2.1 - z.2.2.1 := by
    rcases z with ⟨r, u, p, w, q⟩
    rfl
  rw [heq] at h
  exact h

private theorem witness_after_transverse_exit {F : ℝ → ℝ} {T d : ℝ}
    (hF : HasDerivAt F d T) (hd : 0 < d) {D : Set ℝ} (hD : D ∈ 𝓝 T)
    {Q : ℝ → Prop} (hNear : {s | Q s} ∈ 𝓝 T) (hPrefix : ∀ s < T, Q s) :
    ∃ s ∈ D, F T < F s ∧ ∀ r ≤ s, Q r := by
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhds_iff.mp (inter_mem hD hNear)
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hF).2
  have hPos : ∀ᶠ s in 𝓝[>] T, 0 < slope F T s :=
    hslope.eventually (Ioi_mem_nhds hd)
  have hShort : ∀ᶠ s in 𝓝[>] T, s ∈ Ioo T (T + δ) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show T < T + δ by linarith))] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s, hs, hpos⟩ := (hShort.and hPos).exists
  have hsBall : s ∈ ball T δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith only [hs.2]
  have hdiff : 0 < F s - F T := by
    rw [slope_def_field] at hpos
    simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr hs.1)).mp hpos
  refine ⟨s, (hδQ hsBall).1, sub_pos.mp hdiff, fun r hr => ?_⟩
  rcases lt_or_ge r T with h | h
  · exact hPrefix r h
  · apply (hδQ ?_).2
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hr, hs.2]

private theorem zero_exit_of_endpoint {a t₀ T : ℝ} (hPrev : ∀ s < T, choquardShotDecreasing a t₀ s)
    (hReach : T ∈ initializedDomain a t₀)
    (hu : (initializedShot a t₀ T).2.1 = 0) (hp : (initializedShot a t₀ T).2.2.1 < 0) :
    choquardZeroExit a t₀ := by
  have hc := (choquard_maximal_solves hReach).continuousAt.snd.snd.fst
  have hNear : {s | (initializedShot a t₀ s).2.2.1 < 0} ∈ 𝓝 T :=
    hc.eventually (Iio_mem_nhds hp)
  obtain ⟨s, hs, hval, hpfx⟩ := witness_after_transverse_exit (matter_log_rate hReach).neg
    (neg_pos.mpr hp) ((choquard_reachable_isOpen _ _).mem_nhds hReach)
    hNear (fun s hs => (hPrev s hs).2.2)
  change -(initializedShot a t₀ T).2.1 < -(initializedShot a t₀ s).2.1 at hval
  exact ⟨s, hs, by linarith only [hval, hu], hpfx⟩

private theorem turn_exit_of_endpoint (a M t₀ T : ℝ) (ha₀ : 0 < a) (hM : 1 ≤ M)
    (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hPrev : ∀ s < T, choquardShotDecreasing a t₀ s) (hReach : T ∈ initializedDomain a t₀)
    (hu : 0 < (initializedShot a t₀ T).2.1) (hp : (initializedShot a t₀ T).2.2.1 = 0) :
    choquardTurnExit a t₀ := by
  let z := initializedShot a t₀ T
  have hr : z.1 = Real.exp T := choquard_maximal_radius a t₀ hReach
  have hw : 1 < z.2.2.2.1 := choquard_first_turn_potential a M t₀ T
    ha₀ hM haM h₀ hPrev hReach hu.le hp
  have hder := rate_log_deriv hReach
  have hPos : 0 < z.1 ^ 2 * (z.2.2.2.1 - 1) * z.2.1 - z.2.2.1 := by
    rw [show z.2.2.1 = 0 from hp, sub_zero, hr]
    exact mul_pos (mul_pos (sq_pos_of_pos (Real.exp_pos _)) (sub_pos.mpr hw)) hu
  have hc := (choquard_maximal_solves hReach).continuousAt.snd.fst
  have hNear : {s | 0 < (initializedShot a t₀ s).2.1} ∈ 𝓝 T :=
    hc.eventually (Ioi_mem_nhds hu)
  obtain ⟨s, hs, hval, hpfx⟩ := witness_after_transverse_exit hder hPos
    ((choquard_reachable_isOpen _ _).mem_nhds hReach) hNear (fun s hs => (hPrev s hs).2.1)
  exact ⟨s, hs, hp ▸ hval, hpfx⟩

/-- If the shot ever leaves its decreasing positive prefix, one of
    the two strict first-exit witnesses occurs on that same shot. -/
theorem choquard_exit_of_not_decreasing (a M t₀ : ℝ) (ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hEarly : ∀ s ≤ t₀, choquardShotDecreasing a t₀ s)
    (hFail : ¬ ∀ s, choquardShotDecreasing a t₀ s) :
    choquardZeroExit a t₀ ∨ choquardTurnExit a t₀ := by
  obtain ⟨b, hb⟩ := not_forall.mp hFail
  obtain ⟨T, _, hPrev, hR, hu, hp, hE⟩ := choquard_first_exit a M t₀ b ha₀ hM haM h₀
    ⟨t₀, hEarly⟩ (fun h => hb (h b le_rfl))
  have hNonzero : ¬ ((initializedShot a t₀ T).2.1 = 0 ∧ (initializedShot a t₀ T).2.2.1 = 0) := by
    intro h
    have hz := choquard_no_double_zero (choquard_reachable_isOpen _ _)
      (convex_iff_ordConnected.mpr (choquard_reachable_interval _ _)).isPreconnected hR
      (fun _ ht => choquard_maximal_solves ht) h.1 h.2
    have hs := hPrev (T - 1) (by linarith)
    exact hs.2.1.ne' (hz _ hs.1)
  rcases hE with h | h
  · exact Or.inl (zero_exit_of_endpoint hPrev hR h (lt_of_le_of_ne hp (fun hn => hNonzero ⟨h, hn⟩)))
  · exact Or.inr (turn_exit_of_endpoint a M t₀ T ha₀ hM haM h₀ hPrev hR
      (lt_of_le_of_ne hu (fun hn => hNonzero ⟨hn.symm, h⟩)) h)

theorem choquard_small_zero_exit (a M t₀ : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    choquardZeroExit a t₀ := by
  obtain ⟨_, hPrev, hR, hu, hp⟩ := choquard_small_first_zero a M t₀ ha₀ ha₁ hM haM h₀
  exact zero_exit_of_endpoint hPrev hR hu hp

theorem choquard_large_turn_exit (a M t₀ : ℝ) (ha : 500 ≤ a) (hM : 1 ≤ M)
    (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    choquardTurnExit a t₀ := by
  obtain ⟨T, hPrev, hR, hu, hp⟩ := choquard_large_first_turn a M t₀ ha hM haM h₀
  exact turn_exit_of_endpoint a M t₀ T ((by norm_num : (0 : ℝ) < 500).trans_le ha)
    hM haM h₀ hPrev hR hu hp

end
end C19SchrodingerPoisson
