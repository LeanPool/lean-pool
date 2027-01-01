/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverA
public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom

/-! # Schottky's theorem from the uniformization of the plane without two points

Let `g` omit `0`, `1` with `|g(0)| ≤ K`, and let `Q = max K 2`. If `|g(z)| > Q` for some `|z| ≤
1/2`, then `|g(a)| = Q` for a point `a` of the segment from `0` to `z`. The circle `|w| = Q` is a
compact subset of `ℂ ∖ {0, 1}`; so `g` lifts to the
universal covering `P` with the lift of `a` in a fixed compact disk. By the Schwarz-Pick lemma the
lift of `z` lies in a fixed compact disk too, and `P` is bounded there. -/

public section

open Set Filter Topology Metric Complex

namespace MLC.Near
open MLC.Cusp

/-- Schwarz-Pick for points of `|z| ≤ 1/2` -/
lemma pick_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0
    1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) {a z : ℂ}
    (ha : ‖a‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) (hFa : ‖F a‖ ≤ ρ) : ‖F z‖ ≤ 1 - (1 - ρ) ^ 2 / 16 := by
  have h1 := Pick.pick hF (fun w hw => by simpa using hm (by simpa using hw)) (hz.trans_lt (by
      norm_num)) (ha.trans_lt (by norm_num))
  have hx1 : ‖F z‖ < 1 := by simpa using hm (show z ∈ ball (0 : ℂ)
      1 by rw [mem_ball_zero_iff]; linarith)
  have h2 : ‖F z‖ - ‖F a‖ ≤ ‖F z - F a‖ := norm_sub_norm_le _ _
  have h3 : ‖z - a‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  set x := ‖F z‖
  set y := ‖F a‖
  set d := ‖F z - F a‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have e1 : 3 / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have e2 : 3 / 4 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have e3 : 9 / 16 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by nlinarith
  have e4 : ‖z - a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - a)]
  have e5 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have e6 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have e7 : (1 - x ^ 2) * (1 - y ^ 2) ≤ 1 - x ^ 2 := mul_le_of_le_one_right e5 (by nlinarith)
  have h4 : 9 / 16 * d ^ 2 ≤ 1 - x ^ 2 := calc
    9 / 16 * d ^ 2 ≤ d ^ 2 * ((1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2)) := by nlinarith [sq_nonneg d]
    _ ≤ ‖z - a‖ ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) := h1
    _ ≤ (1 - x ^ 2) * (1 - y ^ 2) := mul_le_of_le_one_left (mul_nonneg e5 e6) e4
    _ ≤ _ := e7
  by_contra! h
  set t := 1 - ρ with ht
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h5 : 15 / 16 * t ≤ d := by nlinarith
  have h6 : (15 / 16 * t) ^ 2 ≤ d ^ 2 := by gcongr
  nlinarith

/-- a compact subset of `X` is covered by a compact part of the disk -/
lemma compact_cover {X S : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X)
    (hc : IsPreconnected X) (hS : IsCompact S) (hSX : S ⊆ X) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w ∈ S, ∃ b : ℂ, ‖b‖ ≤ ρ ∧ P b = w :=
  by
  have hloc : ∀ w ∈ S, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ P '' closedBall 0 ρ ∈ 𝓝 w := fun w hw =>
    by
    obtain ⟨b, hb, rfl⟩ := h.surj hX hc w (hSX hw)
    rw [mem_ball_zero_iff] at hb
    refine ⟨(1 + ‖b‖) / 2, by positivity, by linarith, ?_⟩
    have hs : HasStrictDerivAt P (deriv P b) b :=
      (h.diff.analyticAt (isOpen_ball.mem_nhds (by simpa using hb))).hasStrictDerivAt
    rw [← hs.map_nhds_eq (h.deriv_ne b (by simpa using hb))]
    exact
      image_mem_map
        (mem_of_superset
          (isOpen_ball.mem_nhds
            (show b ∈ ball (0 : ℂ) ((1 + ‖b‖) / 2) by rw [mem_ball_zero_iff]; linarith))
          ball_subset_closedBall)
  choose! r r0 r1 rn using hloc
  obtain ⟨T, hTS, hT⟩ := hS.elim_nhds_subcover (fun w => P '' closedBall 0 (r w)) rn
  obtain ⟨ρ, h0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w ∈ T, r w ≤ ρ :=
    by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨m, hm, hmax⟩ := T.exists_max_image r hne
      exact ⟨r m, r0 m (hTS m hm), r1 m (hTS m hm), hmax⟩
  refine ⟨ρ, h0, hρ1, fun w hw => ?_⟩
  obtain ⟨u, hu, b, hb, e⟩ := mem_iUnion₂.1 (hT hw)
  exact ⟨b, (mem_closedBall_zero_iff.1 hb).trans (hρ u hu), e⟩

/-- **Schottky's theorem**, from the uniformization theorem -/
theorem schottky (hU : CoverFacts.PlaneUnif) : Schottky := fun K =>
  by
  set X : Set ℂ := ({0, 1} : Set ℂ)ᶜ with hXd
  have hXo : IsOpen X := ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
  have hXc : IsConnected X :=
    ((finite_singleton (1 : ℂ)).insert 0).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  obtain ⟨P, hP⟩ :=
    hU X hXo hXc (by rw [hXd, compl_compl]; exact ⟨0, by simp, 1, by simp, zero_ne_one⟩)
  set Q := max K 2 with hQ
  have hQ2 : 2 ≤ Q := le_max_right _ _
  obtain ⟨ρ, h0, h1, hρ⟩ :=
    compact_cover hP hXo hXc.isPreconnected (isCompact_sphere (0 : ℂ) Q) fun w hw =>
      by
      rw [mem_sphere_zero_iff_norm] at hw
      rintro (rfl | rfl)
      · rw [norm_zero] at hw; linarith
      · rw [norm_one] at hw; linarith
  set ρ' := 1 - (1 - ρ) ^ 2 / 16 with hρ'
  have h1' : ρ' < 1 := by have := pow_pos (sub_pos.2 h1) 2; linarith
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℂ) ρ').image_of_continuousOn
        (hP.diff.continuousOn.mono (closedBall_subset_ball h1'))).isBounded.exists_norm_le
  refine ⟨max Q B, fun g hg hgX hgK z hz => ?_⟩
  by_cases hzQ : ‖g z‖ ≤ Q
  · exact hzQ.trans (le_max_left _ _)
  push Not at hzQ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ 1 / 2 := fun t ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1];
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hcont : ContinuousOn (fun t : ℝ => ‖g (t * z)‖) (Icc 0 1) :=
    (hg.continuousOn.comp (by fun_prop) fun t ht => by
        rw [mem_ball_zero_iff]
        exact (hseg t ht).trans_lt (by norm_num)).norm
  obtain ⟨t, ht, hte⟩ :=
    intermediate_value_Icc zero_le_one hcont
      (show Q ∈ Icc _ _ from
        ⟨by have := hgK.trans (le_max_left K 2); rwa [ofReal_zero, zero_mul],
          by rw [ofReal_one, one_mul]; exact hzQ.le⟩)
  set a : ℂ := t * z
  obtain ⟨b, hb, hPb⟩ := hρ (g a) (by rw [mem_sphere_zero_iff_norm]; exact hte)
  obtain ⟨F, f1, f2, f3, f4⟩ :=
    hP.lift g hg (fun w hw => by simpa [hXd] using hgX w hw) a
      (by rw [mem_ball_zero_iff]; linarith [hseg t ht]) b
      (by rw [mem_ball_zero_iff]; linarith) hPb
  have h5 := pick_half h0 h1 f1 f2 (hseg t ht) hz (by rw [f4]; exact hb)
  rw [← f3 z (by rw [mem_ball_zero_iff]; linarith)]
  exact (hB _ (mem_image_of_mem P (mem_closedBall_zero_iff.2 h5))).trans (le_max_right _ _)

end MLC.Near
