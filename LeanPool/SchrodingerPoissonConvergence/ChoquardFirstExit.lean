/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardRadialCoordinate
public import LeanPool.SchrodingerPoissonConvergence.ChoquardSubcritical
public import LeanPool.SchrodingerPoissonConvergence.ChoquardSupercritical

/-! # First exits of the actual normalized radial shots -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Metric
open scoped Topology
noncomputable section

/-- The initialized shot still exists, has positive matter, and its
    matter profile is decreasing. Time here is logarithmic radius. -/
def choquardShotDecreasing (a t₀ t : ℝ) : Prop :=
  let x := choquardLogOrigin a t₀
  let z := choquardMaximal x t₀ t
  t ∈ choquardReachable x t₀ ∧ 0 < z.2.1 ∧ z.2.2.1 < 0

private theorem radial_antitone_from_flux {R : ℝ} {u w p q : ℝ → ℝ}
    (H : ChoquardRadialSegment R u w p q) (hp : ∀ r ∈ Icc 0 R, p r ≤ 0) :
    AntitoneOn u (Icc 0 R) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => p r / r ^ 2)
    (convex_Icc _ _) H.uContinuous ?_ ?_
  · rw [interior_Icc]
    exact fun r hr => (H.uRate r hr).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun r hr => div_nonpos_of_nonpos_of_nonneg (hp r (Ioo_subset_Icc_self hr)) (sq_nonneg r)

private def decreasingBounds (a b : ℝ) : Set ChoquardState :=
  Icc 0 b ×ˢ Icc 0 a ×ˢ Icc (-a * b ^ 2 / 3) 0 ×ˢ Icc 0 (a ^ 2 * b ^ 2 / 6) ×ˢ Icc 0 (a ^ 2 * b ^
    2 / 3)

private theorem decreasingBounds_compact (a b : ℝ) : IsCompact (decreasingBounds a b) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

private theorem compact_state_of_decreasing_prefix (a M t₀ b t : ℝ)
    (ha₀ : 0 < a) (hM : 1 ≤ M) (haM : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) (htb : t ≤ b)
    (h : ∀ s ≤ t, choquardShotDecreasing a t₀ s) :
    choquardMaximal (choquardLogOrigin a t₀) t₀ t ∈ decreasingBounds a (Real.exp b) := by
  let T := Real.exp t
  let B := Real.exp b
  let g := choquardMaximal (choquardLogOrigin a t₀) t₀
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  have ht := (h t le_rfl).1
  have hT : 0 < T := Real.exp_pos _
  have hTB : T ≤ B := Real.exp_le_exp.mpr htb
  have hReach : Real.log T ∈ choquardReachable (choquardLogOrigin a t₀) t₀ := by
    dsimp only [T]
    rwa [Real.log_exp]
  have H : ChoquardRadialSegment T u w p q :=
    choquard_maximal_radial_segment a M t₀ T hM haM h₀ hReach
  have hsign (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ u r ∧ p r ≤ 0 := by
    rcases eq_or_lt_of_le hr.1 with hh | hh
    · subst r
      exact ⟨by simpa [u, f, choquardRadialPath] using ha₀.le, H.pZero.le⟩
    · have hlog : Real.log r ≤ t := (Real.log_le_log hh hr.2).trans_eq (Real.log_exp t)
      obtain ⟨_, hu, hp⟩ := h (Real.log r) hlog
      have heq : f r = ((g (Real.log r)).2.1, (g (Real.log r)).2.2.2.1,
          r * (g (Real.log r)).2.2.1, r * (g (Real.log r)).2.2.2.2) := by
        simp only [f, g, choquardRadialPath, ite_eq_right (not_le_of_gt hh)]
      change 0 ≤ (f r).1 ∧ (f r).2.2.1 ≤ 0
      rw [heq]
      exact ⟨hu.le, mul_nonpos_of_nonneg_of_nonpos hh.le hp.le⟩
  have hanti := radial_antitone_from_flux H (fun r hr => (hsign r hr).2)
  have hU₀ : u 0 = a := by simp [u, f, choquardRadialPath]
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ u r ∧ u r ≤ a := by
    refine ⟨(hsign r hr).1, ?_⟩
    exact (hanti ⟨le_rfl, hT.le⟩ hr hr.1).trans_eq hU₀
  have hTmem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hW := H.potential_upper a hu hTmem
  have hPl := H.matter_flux_lower a hu hTmem
  have hQl := H.potential_flux_nonneg hTmem
  have heq : f T = ((g t).2.1, (g t).2.2.2.1, T * (g t).2.2.1, T * (g t).2.2.2.2) := by
    simp only [f, g, choquardRadialPath, ite_eq_right (not_le_of_gt hT), T, Real.log_exp]
  change 0 ≤ (f T).2.1 ∧ (f T).2.1 ≤ a ^ 2 * T ^ 2 / 6 ∧ (f T).2.2.2 ≤ a ^ 2 * T ^ 3 / 3 at hW
  change -a * T ^ 3 / 3 ≤ (f T).2.2.1 at hPl
  change 0 ≤ (f T).2.2.2 at hQl
  have hU : 0 ≤ (f T).1 ∧ (f T).1 ≤ a := hu T hTmem
  rw [heq] at hW hPl hQl hU
  have hT₂ : T ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hT.le hTB 2
  have hP : -a * T ^ 2 / 3 ≤ (g t).2.2.1 := by
    apply (mul_le_mul_iff_right₀ hT).mp
    convert hPl using 1
    ring
  have hpB : -a * B ^ 2 / 3 ≤ -a * T ^ 2 / 3 := by
    linarith only [mul_le_mul_of_nonneg_left hT₂ ha₀.le]
  have hwB : (g t).2.2.2.1 ≤ a ^ 2 * B ^ 2 / 6 := hW.2.1.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ (sq_nonneg _)) (by norm_num))
  have hQ : (g t).2.2.2.2 ≤ a ^ 2 * T ^ 2 / 3 := by
    apply (mul_le_mul_iff_right₀ hT).mp
    convert hW.2.2 using 1
    ring
  have hQB : (g t).2.2.2.2 ≤ a ^ 2 * B ^ 2 / 3 := hQ.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ (sq_nonneg _)) (by norm_num))
  exact ⟨⟨by rw [choquard_maximal_radius a t₀ ht]; exact hT.le,
      by rw [choquard_maximal_radius a t₀ ht]; exact hTB⟩,
    hU, ⟨hpB.trans hP, (h t le_rfl).2.2.le⟩, ⟨hW.1, hwB⟩,
    ⟨nonneg_of_mul_nonneg_right hQl hT, hQB⟩⟩

/-- A finite boundary of the decreasing prefix is a reachable state
    with zero matter or zero matter rate. The preceding positive
    trajectory cannot disappear at that boundary. -/
theorem choquard_first_exit (a M t₀ b : ℝ) (ha₀ : 0 < a) (hM : 1 ≤ M) (haM : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hStart : ∃ d : ℝ, ∀ s ≤ d, choquardShotDecreasing a t₀ s)
    (hEnd : ¬ ∀ s ≤ b, choquardShotDecreasing a t₀ s) :
    ∃ T ≤ b, (∀ s < T, choquardShotDecreasing a t₀ s) ∧
      let x := choquardLogOrigin a t₀
      let z := choquardMaximal x t₀ T
      T ∈ choquardReachable x t₀ ∧ 0 ≤ z.2.1 ∧ z.2.2.1 ≤ 0 ∧
        (z.2.1 = 0 ∨ z.2.2.1 = 0) := by
  let S := {t : ℝ | ∀ s ≤ t, choquardShotDecreasing a t₀ s}
  let T := sSup S
  have hS : S.Nonempty := hStart
  have hB : b ∈ upperBounds S := by
    intro t ht
    by_contra! hh
    exact hEnd (fun s hs => ht s (hs.trans hh.le))
  have hBound : BddAbove S := ⟨b, hB⟩
  have hTb : T ≤ b := csSup_le hS hB
  have hPrev (s : ℝ) (hs : s < T) : choquardShotDecreasing a t₀ s := by
    obtain ⟨v, hv, hsv⟩ := exists_lt_of_lt_csSup hS hs
    exact hv s hsv.le
  let x := choquardLogOrigin a t₀
  let g := choquardMaximal x t₀
  let seq := fun n : ℕ => T - 1 / ((n : ℝ) + 1)
  have hsT (n : ℕ) : seq n < T := sub_lt_self _ (by positivity)
  have hsLim : Tendsto seq atTop (𝓝 T) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hReach : T ∈ choquardReachable x t₀ :=
    choquard_reaches_of_compact_approach hsLim (fun n => (hPrev _ (hsT n)).1)
      (decreasingBounds_compact a (Real.exp b)) (fun n =>
        compact_state_of_decreasing_prefix a M t₀ b _ ha₀ hM haM h₀ ((hsT n).le.trans hTb)
          (fun s hs => hPrev s (hs.trans_lt (hsT n))))
  have hcont : ContinuousAt g T := (choquard_maximal_solves hReach).continuousAt
  have hU : ContinuousAt (fun s => (g s).2.1) T := hcont.snd.fst
  have hP : ContinuousAt (fun s => (g s).2.2.1) T := hcont.snd.snd.fst
  have hu : 0 ≤ (g T).2.1 := ge_of_tendsto (hU.tendsto.comp hsLim)
    (Eventually.of_forall fun n => (hPrev _ (hsT n)).2.1.le)
  have hp : (g T).2.2.1 ≤ 0 := le_of_tendsto (hP.tendsto.comp hsLim)
    (Eventually.of_forall fun n => (hPrev _ (hsT n)).2.2.le)
  refine ⟨T, hTb, hPrev, hReach, hu, hp, ?_⟩
  by_contra! hn
  have hu₀ : 0 < (g T).2.1 := lt_of_le_of_ne hu hn.1.symm
  have hp₀ : (g T).2.2.1 < 0 := lt_of_le_of_ne hp hn.2
  have hNear : {s | choquardShotDecreasing a t₀ s} ∈ 𝓝 T := by
    filter_upwards [(choquard_reachable_isOpen x t₀).mem_nhds hReach,
      hU.eventually (Ioi_mem_nhds hu₀), hP.eventually (Iio_mem_nhds hp₀)] with s hs hsu hsp
    exact ⟨hs, hsu, hsp⟩
  obtain ⟨δ, hδ, hSub⟩ := Metric.mem_nhds_iff.mp hNear
  have hNext : T + δ / 2 ∈ S := by
    intro s hs
    rcases lt_or_ge s T with h | h
    · exact hPrev s h
    · apply hSub
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hs, hδ]
  linarith only [le_csSup hBound hNext, hδ]

private theorem decreasing_origin_prefix (a M t₀ : ℝ) (ha₀ : 0 < a) (hM : 1 ≤ M)
    (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    ∃ d : ℝ, ∀ s ≤ d, choquardShotDecreasing a t₀ s := by
  obtain ⟨c, hc⟩ := eventually_atBot.mp (choquard_origin_starts_decreasing a ha₀)
  refine ⟨min c t₀, fun s hs => ?_⟩
  obtain ⟨hReach, heq⟩ :=
    choquard_maximal_matches_origin a M t₀ hM haM h₀ (hs.trans (min_le_right c t₀))
  have hSign := hc s (hs.trans (min_le_left c t₀))
  refine ⟨hReach, ?_⟩
  rw [heq]
  exact ⟨hSign.1, hSign.2.1⟩

private theorem radial_values_of_exp (a t₀ t : ℝ) :
    let z := choquardMaximal (choquardLogOrigin a t₀) t₀ t
    choquardRadialPath a t₀ (Real.exp t) =
      (z.2.1, z.2.2.2.1, Real.exp t * z.2.2.1, Real.exp t * z.2.2.2.2) := by
  simp only [choquardRadialPath, ite_eq_right (not_le_of_gt (Real.exp_pos t)), Real.log_exp]

private theorem radial_values_at_pos (a t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    let z := choquardMaximal (choquardLogOrigin a t₀) t₀ (Real.log r)
    choquardRadialPath a t₀ r = (z.2.1, z.2.2.2.1, r * z.2.2.1, r * z.2.2.2.2) := by
  simp only [choquardRadialPath, ite_eq_right (not_le_of_gt hr)]

private theorem weak_radial_prefix (a t₀ T : ℝ) (ha : 0 ≤ a)
    (h : ∀ s ≤ T, let z := choquardMaximal (choquardLogOrigin a t₀) t₀ s
      0 ≤ z.2.1 ∧ z.2.2.1 ≤ 0) :
    ∀ r ∈ Icc 0 (Real.exp T),
      0 ≤ (choquardRadialPath a t₀ r).1 ∧ (choquardRadialPath a t₀ r).2.2.1 ≤ 0 := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with hr₀ | hr₀
  · subst r
    simpa [choquardRadialPath] using ha
  · have hrT := (Real.log_le_log hr₀ hr.2).trans_eq (Real.log_exp T)
    rw [radial_values_at_pos a t₀ hr₀]
    exact ⟨(h _ hrT).1, mul_nonpos_of_nonneg_of_nonpos hr₀.le (h _ hrT).2⟩

private theorem decreasing_or_exit_endpoint (a t₀ T : ℝ)
    (hPrev : ∀ s < T, choquardShotDecreasing a t₀ s)
    (hu : 0 ≤ (choquardMaximal (choquardLogOrigin a t₀) t₀ T).2.1)
    (hp : (choquardMaximal (choquardLogOrigin a t₀) t₀ T).2.2.1 ≤ 0) :
    ∀ s ≤ T, let z := choquardMaximal (choquardLogOrigin a t₀) t₀ s
      0 ≤ z.2.1 ∧ z.2.2.1 ≤ 0 := by
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | h
  · exact ⟨hu, hp⟩
  · exact ⟨(hPrev s h).2.1.le, (hPrev s h).2.2.le⟩

/-- A normalized central amplitude strictly between zero and one has
    a reachable first matter zero with strictly negative rate. -/
theorem choquard_small_first_zero (a M t₀ : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    ∃ T, (∀ s < T, choquardShotDecreasing a t₀ s) ∧
      let x := choquardLogOrigin a t₀
      let z := choquardMaximal x t₀ T
      T ∈ choquardReachable x t₀ ∧ z.2.1 = 0 ∧ z.2.2.1 < 0 := by
  let x := choquardLogOrigin a t₀
  let g := choquardMaximal x t₀
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  let Rb := 2 + Real.pi / Real.sqrt (1 - a)
  let b := Real.log Rb
  have hK : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (sub_pos.2 ha₁)
  have hRb : 0 < Rb := by dsimp only [Rb]; positivity
  have hu₀ : u 0 = a := by simp [u, f, choquardRadialPath]
  have hEnd : ¬ ∀ s ≤ b, choquardShotDecreasing a t₀ s := by
    intro h
    have H : ChoquardRadialSegment Rb u w p q :=
      choquard_maximal_radial_segment a M t₀ Rb hM haM h₀ (h b le_rfl).1
    have hW := weak_radial_prefix a t₀ b ha₀.le
      (fun s hs => ⟨(h s hs).2.1.le, (h s hs).2.2.le⟩)
    have hN : ∀ r ∈ Icc 0 Rb, 0 ≤ u r := by
      intro r hr
      apply (hW r ?_).1
      simpa only [b, Real.exp_log hRb] using hr
    have hPos (r : ℝ) (hr : 0 < r) (hrR : r ≤ Rb) : 0 < u r := by
      change 0 < (choquardRadialPath a t₀ r).1
      rw [radial_values_at_pos a t₀ hr]
      exact (h _ (Real.log_le_log hr hrR)).2.1
    have hbLen : 1 + Real.pi / Real.sqrt (1 - u 0) < Rb := by rw [hu₀]; dsimp only [Rb]; linarith
    have hC := choquard_subcritical_segment H (hu₀.symm ▸ ha₁) hN 1 (by norm_num) hbLen
    apply hC
    rw [hu₀]
    exact ⟨hPos 1 (by norm_num) (by dsimp only [Rb]; linarith only [div_pos Real.pi_pos hK]),
      hPos _ (by positivity) (by dsimp only [Rb]; linarith)⟩
  obtain ⟨T, _, hPrev, hT, huT, hpT, hExit⟩ := choquard_first_exit a M t₀ b ha₀ hM haM h₀
    (decreasing_origin_prefix a M t₀ ha₀ hM haM h₀) hEnd
  let R := Real.exp T
  have hR : 0 < R := Real.exp_pos _
  have H : ChoquardRadialSegment R u w p q := choquard_maximal_radial_segment a M t₀ R hM haM h₀
    (by dsimp only [R]; rwa [Real.log_exp])
  have hN := weak_radial_prefix a t₀ T ha₀.le
    (decreasing_or_exit_endpoint a t₀ T hPrev huT hpT)
  have hpAnti : AntitoneOn p (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => r ^ 2 * (w r - 1) * u r)
      (convex_Icc _ _) H.pContinuous ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (H.pRate r hr).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      have hsign := H.signed_shooting_comparison (-1) (by rw [hu₀]; linarith only [ha₁])
        (fun s hs => (hN s hs).1) (Ioo_subset_Icc_self hr)
      have hnr := (hN r (Ioo_subset_Icc_self hr)).1
      rw [hu₀] at hsign
      have hw₁ : w r - 1 ≤ 0 := by linarith only [ha₁, hsign, hnr]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw₁) hnr
  have hHalf : 0 < R / 2 := by positivity
  have hlog : Real.log (R / 2) < T := (Real.log_lt_log hHalf (by linarith only [hR])).trans_eq
    (Real.log_exp T)
  have hpMid : p (R / 2) < 0 := by
    change (choquardRadialPath a t₀ (R / 2)).2.2.1 < 0
    rw [radial_values_at_pos a t₀ hHalf]
    exact mul_neg_of_pos_of_neg hHalf (hPrev _ hlog).2.2
  have hpR := (hpAnti ⟨hHalf.le, by linarith only [hR]⟩ ⟨hR.le, le_rfl⟩
    (by linarith only [hR])).trans_lt hpMid
  change (choquardRadialPath a t₀ (Real.exp T)).2.2.1 < 0 at hpR
  rw [radial_values_of_exp a t₀ T] at hpR
  have hpStrict : (g T).2.2.1 < 0 := neg_of_mul_neg_right hpR hR.le
  exact ⟨T, hPrev, hT, hExit.resolve_right hpStrict.ne, hpStrict⟩

/-- The comparison at `√(6/a)` makes a large initialized shot leave
    the decreasing branch with positive matter and zero matter rate. -/
theorem choquard_large_first_turn (a M t₀ : ℝ) (ha : 500 ≤ a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    ∃ T, (∀ s < T, choquardShotDecreasing a t₀ s) ∧
      let x := choquardLogOrigin a t₀
      let z := choquardMaximal x t₀ T
      T ∈ choquardReachable x t₀ ∧ 0 < z.2.1 ∧ z.2.2.1 = 0 := by
  let x := choquardLogOrigin a t₀
  let g := choquardMaximal x t₀
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  let Rb := Real.sqrt (6 / a)
  let b := Real.log Rb
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 500).trans_le ha
  have hRb : 0 < Rb := Real.sqrt_pos.2 (div_pos (by norm_num) ha₀)
  have hu₀ : u 0 = a := by simp [u, f, choquardRadialPath]
  have hImpossible (R : ℝ) (H : ChoquardRadialSegment R u w p q) (hR : Rb ≤ R)
      (hS : ∀ r ∈ Icc 0 R, 0 ≤ u r ∧ p r ≤ 0) : False := by
    have hp := H.supercritical_positive_flux (hu₀.symm ▸ ha) (by rwa [hu₀])
      (fun r hr => (hS r hr).1) (radial_antitone_from_flux H fun r hr => (hS r hr).2)
    rw [hu₀] at hp
    exact (not_le_of_gt hp) (hS Rb ⟨hRb.le, hR⟩).2
  have hEnd : ¬ ∀ s ≤ b, choquardShotDecreasing a t₀ s := by
    intro h
    have H : ChoquardRadialSegment Rb u w p q :=
      choquard_maximal_radial_segment a M t₀ Rb hM haM h₀ (h b le_rfl).1
    have hS := weak_radial_prefix a t₀ b ha₀.le
      (fun s hs => ⟨(h s hs).2.1.le, (h s hs).2.2.le⟩)
    exact hImpossible Rb H le_rfl (by simpa only [b, Real.exp_log hRb] using hS)
  obtain ⟨T, _, hPrev, hT, huT, hpT, hExit⟩ := choquard_first_exit a M t₀ b ha₀ hM haM h₀
    (decreasing_origin_prefix a M t₀ ha₀ hM haM h₀) hEnd
  let R := Real.exp T
  have hR : 0 < R := Real.exp_pos _
  have H : ChoquardRadialSegment R u w p q := choquard_maximal_radial_segment a M t₀ R hM haM h₀
    (by dsimp only [R]; rwa [Real.log_exp])
  have hS := weak_radial_prefix a t₀ T ha₀.le
    (decreasing_or_exit_endpoint a t₀ T hPrev huT hpT)
  have hshort : R < Rb := lt_of_not_ge (fun h => hImpossible R H h hS)
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have hanti := radial_antitone_from_flux H (fun r hr => (hS r hr).2)
  have hW := H.potential_upper a (fun r hr => ⟨(hS r hr).1,
    (hanti ⟨le_rfl, hR.le⟩ hr hr.1).trans_eq hu₀⟩) hRmem
  have hsign := H.signed_shooting_comparison 1 (by rw [hu₀]; linarith only [ha])
    (fun r hr => (hS r hr).1) hRmem
  rw [hu₀] at hsign
  have hpow : R ^ 2 < 6 / a :=
    (pow_lt_pow_left₀ hshort hR.le (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt (by positivity))
  have hmul := mul_lt_mul_of_pos_left hpow (sq_pos_of_pos ha₀)
  have heq : a ^ 2 * (6 / a) = 6 * a := by field_simp
  rw [heq] at hmul
  have huR : 0 < u R := by linarith only [hsign, hW.2.1, hmul]
  change 0 < (choquardRadialPath a t₀ (Real.exp T)).1 at huR
  rw [radial_values_of_exp a t₀ T] at huR
  exact ⟨T, hPrev, hT, huR, hExit.resolve_left huR.ne'⟩

/-- At a first stationary point of positive matter the potential has
    already crossed one. Thus the zero of the outgoing rate is transverse. -/
theorem choquard_first_turn_potential (a M t₀ T : ℝ) (ha₀ : 0 < a) (hM : 1 ≤ M)
    (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hPrev : ∀ s < T, choquardShotDecreasing a t₀ s)
    (hReach : T ∈ choquardReachable (choquardLogOrigin a t₀) t₀)
    (hu : 0 ≤ (choquardMaximal (choquardLogOrigin a t₀) t₀ T).2.1)
    (hp : (choquardMaximal (choquardLogOrigin a t₀) t₀ T).2.2.1 = 0) :
    1 < (choquardMaximal (choquardLogOrigin a t₀) t₀ T).2.2.2.1 := by
  let R := Real.exp T
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  have hR : 0 < R := Real.exp_pos _
  have hRmem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have H : ChoquardRadialSegment R u w p q := choquard_maximal_radial_segment a M t₀ R hM haM h₀
    (by dsimp only [R]; rwa [Real.log_exp])
  have hN := weak_radial_prefix a t₀ T ha₀.le
    (decreasing_or_exit_endpoint a t₀ T hPrev hu hp.le)
  by_contra! hBad
  have hBadR : w R ≤ 1 := by
    change (choquardRadialPath a t₀ (Real.exp T)).2.1 ≤ 1
    rw [radial_values_of_exp a t₀ T]
    exact hBad
  have hpAnti : AntitoneOn p (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => r ^ 2 * (w r - 1) * u r)
      (convex_Icc _ _) H.pContinuous ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (H.pRate r hr).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have hw := (H.potential_monotone hr' hRmem hr.2.le).trans hBadR
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hw)) (hN r hr').1
  have hHalf : 0 < R / 2 := by positivity
  have hlog : Real.log (R / 2) < T := (Real.log_lt_log hHalf (by linarith only [hR])).trans_eq
    (Real.log_exp T)
  have hMid : p (R / 2) < 0 := by
    change (choquardRadialPath a t₀ (R / 2)).2.2.1 < 0
    rw [radial_values_at_pos a t₀ hHalf]
    exact mul_neg_of_pos_of_neg hHalf (hPrev _ hlog).2.2
  have hP := (hpAnti ⟨hHalf.le, by linarith only [hR]⟩ hRmem (by linarith only [hR])).trans_lt hMid
  change (choquardRadialPath a t₀ (Real.exp T)).2.2.1 < 0 at hP
  rw [radial_values_of_exp a t₀ T] at hP
  simp only [hp, mul_zero, lt_irrefl] at hP

end
end C19SchrodingerPoisson
