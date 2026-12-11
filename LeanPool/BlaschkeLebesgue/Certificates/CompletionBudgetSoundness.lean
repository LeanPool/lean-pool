/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.CompletionBudget
public import LeanPool.BlaschkeLebesgue.Certificates.MainAssembly
public import LeanPool.BlaschkeLebesgue.Certificates.ProjectiveAnalyticBounds

/-! Each opposite-edge partition has the same total deficit. A lower bound depending
on that shared deficit can use the actual threshold needed in each radius interval. -/

public noncomputable section

open Set

namespace BlaschkeLebesgue.Certificates.CompletionBudget

open FixedPoint ClippedHull ProjectiveAnalyticBounds BalancedContacts.Opposite

/-- The capped affine contribution as a function of the total deficit, interpreted in the
reals. -/
@[expose] def averageReal (A : ℝ) : ℝ :=
  min (427 / 200000) (133 / 2000 * A - 579 / 200000)

/-- The target completion bound for an edge pair, with a correction for its share of the
deficit. -/
@[expose] def pairLower (a b : ℝ) : ℝ :=
  averageReal (a + b) - 1093 / 50000 * (a - (a + b) / 3)

theorem average_cast (x : ℚ) : (average x : ℝ) = averageReal x := by
  push_cast [average, averageReal]
  rfl

theorem dyadic_cast (p : ℕ) (v : ℤ) : (dyadic p v : ℝ) = value p v := by
  simp [dyadic, value, scale]

theorem averageReal_mono : Monotone averageReal := by
  intro x y h
  exact min_le_min le_rfl (by linarith)

theorem bucketCheck_sound (i : Fin 512) (hc : bucketCheck i = true) :
    secantCheck 128 64 i 512 = true ∧ 259 / 625 <
      secantBound i 512 - (secantResponse i 512 : ℝ) +
      24 / 23 * averageReal (16 * (3 / 8 - (radiusSquaredCut (i + 1) 512 : ℝ))) := by
  unfold bucketCheck at hc
  cases he : secantEvaluation 128 64 i 512 with
  | none => simp [he] at hc
  | some pair =>
    rcases pair with ⟨s, m⟩
    simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨by simp only [secantCheck, he, Bool.and_eq_true]; exact hc.1, ?_⟩
    have hin := (secantEvaluation_sound he (secant_sqrt_checks ⟨i, by omega⟩)
      (secant_sqrt_checks ⟨i + 1, by omega⟩)).2.1
    have hq : secantResponse i 512 - 24 / 23 * average (deficitLower i) < dyadic 128 m.lo := by
      simpa only [secantResponse, deficitLower, mul_assoc] using hc.2
    have hr := (Rat.cast_lt (K := ℝ)).2 hq
    push_cast [average_cast, dyadic_cast, deficitLower] at hr
    linarith

theorem volume_bound_of_hull_budget
    (hull : ∀ (c : BalancedContacts 4 Space), 60849 / 100000 ≤ c.radius →
      ∀ {hne : (clippedOuter c.radius (Set.range c.point)).Nonempty} (hR1 : c.radius ≤ 1),
      259 / 625 < (47 * bodyVolume (clippedInnerBody c.radius (Set.range c.point) hne hR1) -
        bodyVolume (clippedOuterBody c.radius (Set.range c.point) hne)) / 46 +
        24 / 23 * averageReal c.totalDeficit)
    (hp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 2/25 → pairLower a b ≤ Completion.F a b) :
    ConstantWidthVolumeBound := by
  apply unitWidthVolumeBound_iff.mp
  intro K _ hK
  obtain ⟨L, ball, hL, hb, _, _, _, hvol⟩ :=
    exists_centered_unit_body (by norm_num : (0 : ℝ) < 1) hK
  norm_num at hvol
  suffices h : (259 / 625 : ℝ) < bodyVolume L by rwa [hvol] at h
  by_cases hr : ball.radius ≤ 60849 / 100000
  · exact ball.volume_gt_of_radius_le_radial_cutoff hL hr
  have hR := (lt_of_not_ge hr).le
  obtain ⟨contact, _⟩ := ball.exists_contacts_with_deficit_budget hL hR
  let c := contact.toBalancedContacts
  have hcR : 60849 / 100000 ≤ c.radius := by simpa [c, contact.radius_eq] using hR
  have hcontacts : Set.range c.point ⊆ (L : Set Space) := by
    rintro _ ⟨i, rfl⟩
    change contact.point i ∈ L
    simpa only [hb, add_zero] using contact.point_mem i
  have hball : ∀ z ∈ L, ‖z‖ ≤ c.radius := by
    intro z hz
    change ‖z‖ ≤ contact.radius
    rw [contact.radius_eq, ball.radius_eq]
    simpa only [hb, sub_zero] using norm_sub_le_enclosingRadius L ball.center hz
  have hR1 : c.radius < 1 := by nlinarith [c.radius_sq_le (by decide)]
  have hA := (c.deficit_budget hcR).2.2.le
  have hv := hull c hcR (hne := hL.clippedOuter_nonempty hcontacts hball) hR1.le
  have hf := clipped_volume_ge_completion_sum c hL hcontacts hball hA hR1
  dsimp only at hf
  have hsum : 3 * averageReal c.totalDeficit ≤
      ∑ j : Fin 3, Completion.F (pairEdgeBudget c j) (pairCrossBudget c j) := by
    have hbnd (j : Fin 3) := pair_rectangle_bounds c hA j
    have h (j : Fin 3) : averageReal c.totalDeficit -
        1093/50000 * (pairEdgeBudget c j - c.totalDeficit/3) ≤
        Completion.F (pairEdgeBudget c j) (pairCrossBudget c j) := by
      have hdom := hbnd j
      simpa only [pairLower, pair_budgets_sum] using
        hp _ _ hdom.1 hdom.2.1 (by linarith [hdom.2.2.1])
    have htotal := sum_pairEdgeBudget c
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at htotal ⊢
    linarith only [h 0, h (Fin.succ 0), h (Fin.succ (Fin.succ 0)), htotal]
  linarith only [hv, hf, hsum]

theorem volume_bound_of_checks
    (edges : ∀ i : Fin 32, ∀ j : Fin 100, edgeSignCheck 128 64 i j 32 100 = true)
    (bases : ∀ i : Fin 32, baselineSignCheck 128 64 i 32 = true)
    (buckets : ∀ i : Fin 512, bucketCheck i = true)
    (hp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 2/25 → pairLower a b ≤ Completion.F a b) :
    ConstantWidthVolumeBound := by
  apply volume_bound_of_hull_budget _ hp
  intro c hcR hne hR1
  obtain ⟨i, hlo, hhi⟩ := radius_bucket_cover hcR (c.radius_sq_le (by decide))
  have hcheck := bucketCheck_sound i (buckets i)
  have hv := c.clipped_volume_ge_certified_bucket edges bases i hcheck.1 hlo hhi
    (hne := hne) (by linarith) hR1
  have hmin := averageReal_mono (c.deficit_in_radius_bucket i hlo hhi).1
  linarith only [hv, hmin, hcheck.2]

end BlaschkeLebesgue.Certificates.CompletionBudget
