/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Tube.Inputs
import LeanPool.FPPFluctuations.Cells.Connect.Geometry
import LeanPool.FPPFluctuations.Cells.Rect.Geometry
import LeanPool.FPPFluctuations.Cells.Rect.Point
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Profiles
import LeanPool.FPPFluctuations.Cells.Amp

/-! # Rectangle deviations at fixed length ratios

The extension and shortening comparison uses the dyadic connection at length
`s / 16`. The point bound from the chain controls any generations above the
reference length and also applies to the two comparison chords.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace FPPFluctuations.Cells

open Record
open IsotropicVariance.Paper.Proofs.Profiles

universe u

private theorem rect_connection {X : Setting.{u} 1} {M t w κ a : ℝ}
    (hM : X.IsUpperBound M) (hM₀ : 0 ≤ M) (ht : 16 ≤ t) (hκ : 1 ≤ κ)
    (ha : 0 < a) (ha₁ : a < 1)
    (hstep : ∀ j : ℕ, 8 ≤ genScale t j → ∀ p q : Pt 1,
      1 / 3 * genScale t j ≤ dist p q → dist p q ≤ genScale t j →
      Cited.IsOs X.P 1 (2 * a ^ j * κ) (fun ω => X.passTime ω p q - dist p q))
    {I : Set (Pt 1)} {p x e : Pt 1} (he : ‖e‖ = 1) (hx : x + t • e = p)
    (hI : IsRectBox I p) (hdiam : ∀ u ∈ I, ∀ v ∈ I, dist u v ≤ t / 8)
    (hperp : ∀ z ∈ I, ‖perp e (z - p)‖ ≤ w) :
    ∃ V : X.Ω → ℝ,
      Cited.IsOs X.P 1 ((16 * connectSeries a + (9 * (M + 1) + 1) / Real.log 2) * κ) V ∧
      (∀ ω, 0 ≤ V ω) ∧ ∀ ω z, z ∈ I →
        X.passTime ω x z - ⟪z - x, e⟫ ≤ V ω + w ^ 2 / t := by
  have hp := rect_center_mem hI
  obtain ⟨g, r₀, r, hr₀, hr, hg, rfl⟩ := hI
  have hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8 := by
    intro v hv
    have h := hdiam (g v) (mem_image_of_mem g hv) p hp
    rwa [← hg, g.dist_map, dist_zero_right] at h
  have hw : ∀ z ∈ g '' stdBox r₀ r, ‖perp e (z - x)‖ ≤ w := by
    intro z hz
    rw [rect_perp_sub_center he hx]
    exact hperp z hz
  obtain ⟨V, hV, hV₀, hVpt⟩ :=
    connect_box_bound X hM hM₀ ht hκ ha ha₁ he (hg.trans hx.symm) hr₀ hr hrad hw hstep
  refine ⟨V, ?_, hV₀, ?_⟩
  · norm_num at hV
    exact hV
  · rintro ω _ ⟨v, hv, rfl⟩
    exact hVpt ω v hv

private theorem rect_generation_bound {X : Setting.{u} 1} {L A t G : ℝ}
    (htrial : TrialScale X L A) (ht : 0 < t) (hG : 0 < G)
    (hpoint : ∀ p q : Pt 1, 1 ≤ dist p q → dist p q ≤ t →
      Cited.IsOs X.P 1 (G * trialQ L A (dist p q))
        (fun ω => |X.passTime ω p q - dist p q|))
    (j : ℕ) (hj : 8 ≤ genScale t j) (p q : Pt 1)
    (hlo : 1 / 3 * genScale t j ≤ dist p q) (hhi : dist p q ≤ genScale t j) :
    Cited.IsOs X.P 1 (2 * ((2 : ℝ) ^ (-rhoExp)) ^ j * (G * trialQ L A t))
      (fun ω => X.passTime ω p q - dist p q) := by
  have hs : 1 ≤ dist p q := by linarith only [hj, hlo]
  have hgen : genScale t j ≤ t := by
    unfold genScale
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) ht.le
  have hQ : 0 < trialQ L A (dist p q) := zero_lt_one.trans_le (rect_trialQ_one_le htrial hs)
  have habs := hpoint p q hs (hhi.trans hgen)
  have hexc := habs.mono zero_le_one (mul_pos hG hQ)
    ((aemeasurable_passTime p q).sub_const _) (ae_of_all _ fun _ => le_abs_self _)
  have hdecay : ((2 : ℝ) ^ (-rhoExp)) ^ j = (((2 : ℝ) ^ j)⁻¹) ^ rhoExp := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hscale : 0 < G * trialQ L A (genScale t j) :=
    mul_pos hG (hQ.trans_le (rect_trialQ_mono htrial dist_nonneg hhi))
  apply hexc.mono_scale zero_le_one (mul_pos hG hQ)
  calc
    _ ≤ G * trialQ L A (genScale t j) :=
      mul_le_mul_of_nonneg_left (rect_trialQ_mono htrial dist_nonneg hhi) hG.le
    _ ≤ 2 * (G * trialQ L A (genScale t j)) := by linarith only [hscale]
    _ = _ := by
      rw [genScale, mul_comm t, rect_trialQ_mul htrial (by positivity) ht.le, hdecay]
      ring

private theorem rect_cellDev_aemeasurable {X : Setting.{u} 1} {M s : ℝ}
    (hM : X.IsUpperBound M) (hM₀ : 0 ≤ M)
    {I J : Set (Pt 1)} (hd : ∀ u ∈ I, ∀ v ∈ J, dist u v ≤ 2 * s) :
    AEMeasurable (cellDev X I J) X.P := by
  unfold cellDev
  apply aemeasurable_iSup₂_of_continuous (continuous_abs_passTime_sub_dist hM · I J)
    _ (fun (u : I) (v : J) => aemeasurable_abs_passTime_sub_dist X u v)
  intro ω
  refine ⟨(M + 1) * (2 * s), ?_⟩
  rintro _ ⟨⟨u, v⟩, rfl⟩
  have huv := hd u u.property v v.property
  have hpass := (passTime_le_mul_dist hM hM₀ ω u v).trans
    (mul_le_mul_of_nonneg_left huv hM₀)
  change |X.passTime ω u v - dist (u : Pt 1) v| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hpass, passTime_nonneg ω u v, huv,
    dist_nonneg (x := (u : Pt 1)) (y := v)]

private theorem rect_isOs_cellDev {X : Setting.{u} 1} {M L A s C₀ G : ℝ}
    (hM : X.IsUpperBound M) (hM₀ : 0 ≤ M) (htrial : TrialScale X L A)
    (hs : 256 ≤ s) (hC₀ : 0 < C₀) (hG : 2 ≤ G)
    (hpoint : ∀ p q : Pt 1, 1 ≤ dist p q → dist p q ≤ 2 * s →
      Cited.IsOs X.P 1 (G * trialQ L A (dist p q))
        (fun ω => |X.passTime ω p q - dist p q|))
    {p q : Pt 1} (hd : dist p q = s) {I J : Set (Pt 1)}
    (hI : IsRectBox I p) (hJ : IsRectBox J q)
    (hdiamI : ∀ u ∈ I, ∀ v ∈ I, dist u v ≤ s / 128)
    (hdiamJ : ∀ u ∈ J, ∀ v ∈ J, dist u v ≤ s / 128)
    (hlineI : ∀ z ∈ I, infDist z (line[ℝ, p, q] : Set (Pt 1)) ≤ C₀ * trialW L A s)
    (hlineJ : ∀ z ∈ J, infDist z (line[ℝ, p, q] : Set (Pt 1)) ≤ C₀ * trialW L A s) :
    Cited.IsOs X.P 1
      ((4 * (16 * connectSeries ((2 : ℝ) ^ (-rhoExp)) + (9 * (M + 1) + 1) / Real.log 2) * G +
        2 * (G * (2 : ℝ) ^ rhoExp) + (68 * C₀ ^ 2 + 1) / Real.log 2) * trialQ L A s)
      (cellDev X I J) := by
  have hs₀ : 0 < s := by linarith only [hs]
  have hG₀ : 0 < G := by linarith only [hG]
  let t := s / 16
  let Q := trialQ L A s
  let w := C₀ * trialW L A s
  let a := (2 : ℝ) ^ (-rhoExp)
  let K := 16 * connectSeries a + (9 * (M + 1) + 1) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [rhoExp])
  have hS : 0 ≤ connectSeries a := by
    simpa only [Finset.range_zero, Finset.sum_empty] using connect_sum_le_series ha ha₁ 0
  have hK : 0 < K := by dsimp only [K]; positivity
  have ht : 16 ≤ t := by dsimp only [t]; linarith only [hs]
  have ht₀ : 0 < t := by linarith only [ht]
  have htQ : 1 ≤ trialQ L A t := rect_trialQ_one_le htrial (by linarith only [ht])
  have hQ : 1 ≤ Q := rect_trialQ_one_le htrial (by linarith only [hs])
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hκ : 1 ≤ G * trialQ L A t := by nlinarith only [hG, htQ]
  have hstep := rect_generation_bound htrial ht₀ hG₀
    (fun p q hlo hhi => hpoint p q hlo (hhi.trans (by dsimp only [t]; linarith only [hs])))
  obtain ⟨e, x, y, x', y', he, heq, hxy, hxy', hin, hin', hx, hx', hy, hy', _⟩ :=
    exists_profile_points hs₀ hd.ge
  simp only [hd] at heq hxy hxy'
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hI₀ := rect_center_mem hI
  have hJ₀ := rect_center_mem hJ
  have hpi : ∀ z ∈ I, ‖perp e (z - p)‖ ≤ w :=
    fun z hz => rect_perp_le_of_infDist hs₀ he heq (hlineI z hz)
  have hpj : ∀ z ∈ J, ‖perp e (z - q)‖ ≤ w := by
    intro z hz
    rw [← rect_perp_sub_center he (a := p) (t := s) (by rw [← heq]; abel)]
    exact rect_perp_le_of_infDist hs₀ he heq (hlineJ z hz)
  have hdi : ∀ u ∈ I, ∀ v ∈ I, dist u v ≤ t / 8 := by
    simpa only [show t / 8 = s / 128 by dsimp only [t]; ring] using hdiamI
  have hdj : ∀ u ∈ J, ∀ v ∈ J, dist u v ≤ t / 8 := by
    simpa only [show t / 8 = s / 128 by dsimp only [t]; ring] using hdiamJ
  obtain ⟨Vx, hVx, hx₀, hxpt⟩ := rect_connection hM hM₀ ht hκ ha ha₁ hstep he hx hI hdi hpi
  obtain ⟨Vx', hVx', hx'₀, hx'pt⟩ := rect_connection hM hM₀ ht hκ ha ha₁ hstep hne hx' hI hdi
    (fun z hz => by rw [rect_perp_neg_dir]; exact hpi z hz)
  obtain ⟨Vy, hVy, hy₀, hypt⟩ := rect_connection hM hM₀ ht hκ ha ha₁ hstep hne hy hJ hdj
    (fun z hz => by rw [rect_perp_neg_dir]; exact hpj z hz)
  obtain ⟨Vy', hVy', hy'₀, hy'pt⟩ := rect_connection hM hM₀ ht hκ ha ha₁ hstep he hy' hJ hdj hpj
  let θt := K * (G * trialQ L A t)
  let θs := G * (2 : ℝ) ^ rhoExp * Q
  have hθt : 0 < θt := mul_pos hK (zero_lt_one.trans_le hκ)
  have hθs : 0 < θs := mul_pos (mul_pos hG₀ (Real.rpow_pos_of_pos (by norm_num) _)) hQ₀
  have hchord (u v : Pt 1) (h₁ : 1 ≤ dist u v) (h₂ : dist u v ≤ 2 * s) :
      Cited.IsOs X.P 1 θs (fun ω => |X.passTime ω u v - dist u v|) := by
    apply (hpoint u v h₁ h₂).mono_scale zero_le_one
      (mul_pos hG₀ (zero_lt_one.trans_le (rect_trialQ_one_le htrial h₁)))
    have h := rect_trialQ_mono htrial dist_nonneg h₂
    rw [rect_trialQ_mul htrial (by norm_num) hs₀.le] at h
    exact (mul_le_mul_of_nonneg_left h hG₀.le).trans_eq (by dsimp only [θs, Q]; ring)
  have hxyos := hchord x y (by linarith only [hxy, hs]) (by linarith only [hxy, hs])
  have hxy'os := hchord x' y' (by linarith only [hxy', hs]) (by linarith only [hxy', hs])
  have hdist (u : Pt 1) (hu : u ∈ I) (v : Pt 1) (hv : v ∈ J) : dist u v ≤ 2 * s := by
    linarith only [dist_triangle4 u p q v, hdiamI u hu p hI₀, hdiamJ q hJ₀ v hv, hd, hs]
  have hw : w ^ 2 = C₀ ^ 2 * (s * Q) := by
    dsimp only [w, trialW, Q]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hs₀.le hQ₀.le)]
  have hE : 4 * (w ^ 2 / t) + 4 * w ^ 2 / s = (68 * C₀ ^ 2) * Q := by
    rw [hw]
    dsimp only [t]
    field_simp
    ring
  have hOs := isOs_of_le_six hθt hθt hθt hθt hθs hθs
    hVx hVx' hVy hVy' hxyos hxy'os (E := (68 * C₀ ^ 2) * Q)
    (show 0 ≤ (68 * C₀ ^ 2) * Q by positivity)
    (rect_cellDev_aemeasurable hM hM₀ hdist) (by
      have : Nonempty I := ⟨⟨p, hI₀⟩⟩
      have : Nonempty J := ⟨⟨q, hJ₀⟩⟩
      intro ω
      refine ciSup_le fun ⟨u, hu⟩ => ciSup_le fun ⟨v, hv⟩ => ?_
      have hxω := hxpt ω u hu
      have hx'ω := hx'pt ω u hu
      have hyω := hypt ω v hv
      have hy'ω := hy'pt ω v hv
      rw [inner_neg_right, sub_neg_eq_add] at hx'ω hyω
      have hex := rect_chord_excess hs₀ he heq (hdiamI u hu p hI₀) (hdiamJ v hv q hJ₀)
        (hpi u hu) (hpj v hv)
      have hinle : ⟪v - u, e⟫ ≤ dist u v := by
        rw [dist_comm, dist_eq_norm]
        exact inner_le_norm he _
      have hW : 0 ≤ w ^ 2 / t := div_nonneg (sq_nonneg _) ht₀.le
      have hb := profile_pointwise hM ω hin hin' hxω hx'ω hyω hy'ω hex hinle
        (add_nonneg (hx₀ ω) hW) (add_nonneg (hx'₀ ω) hW)
        (add_nonneg (hy₀ ω) hW) (add_nonneg (hy'₀ ω) hW)
      simp only [max_eq_left (hx₀ ω), max_eq_left (hx'₀ ω), max_eq_left (hy₀ ω),
        max_eq_left (hy'₀ ω), max_eq_left (abs_nonneg (_ : ℝ))]
      linarith only [hb, hE])
  apply hOs.mono_scale zero_le_one (by positivity)
  have htQs : trialQ L A t ≤ Q :=
    rect_trialQ_mono htrial ht₀.le (by dsimp only [t]; linarith only [hs])
  have hθt' : θt ≤ K * G * Q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htQs hG₀.le) hK.le
  have hE' : ((68 * C₀ ^ 2) * Q + 1) / Real.log 2 ≤ ((68 * C₀ ^ 2 + 1) * Q) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith only [hQ]) hlog.le
  change _ ≤ (4 * K * G + 2 * (G * (2 : ℝ) ^ rhoExp) + (68 * C₀ ^ 2 + 1) / Real.log 2) * Q
  have hsum : (4 * K * G + 2 * (G * (2 : ℝ) ^ rhoExp) + (68 * C₀ ^ 2 + 1) / Real.log 2) * Q =
      4 * (K * G * Q) + 2 * θs + ((68 * C₀ ^ 2 + 1) * Q) / Real.log 2 := by dsimp only [θs]; ring
  rw [hsum]
  linarith only [hθt', hE']

/-- The rectangle estimate at every fixed length ratio, using the exact
CELL-2b chain moment for the point costs above the reference length. -/
theorem lintegral_exp_rectDev_of_chain (m M : ℝ)
    (chain : ∃ θ C : ℝ, 0 < θ ∧ ∀ (X : Setting.{u} 1)
      (_ : X.IsNormalized) (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
      TrialScale X L A → ∀ (k : ℕ), 1 ≤ k → ∀ l : ℝ, (k : ℝ) * L ≤ l → l ≤ 2 * k * L →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |X.TRV l ω - l| / A)) ∂X.P ≤ ENNReal.ofReal (C ^ k)) :
    FPPFluctuations.Tube.rectangleEstimate.{u} m M := by
  intro C₀ c₁ c₂ hC₀ hc₁ _hc
  obtain ⟨G, hG, hpoint⟩ := rect_isOs_point_of_chain m M (2 * c₂) chain
  let a := (2 : ℝ) ^ (-rhoExp)
  let K := 16 * connectSeries a + (9 * (max 0 M + 1) + 1) / Real.log 2
  let D := 4 * K * G + 2 * (G * (2 : ℝ) ^ rhoExp) + (68 * C₀ ^ 2 + 1) / Real.log 2
  have hG₀ : 0 < G := by linarith only [hG]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [rhoExp])
  have hS : 0 ≤ connectSeries a := by
    simpa only [Finset.range_zero, Finset.sum_empty] using connect_sum_le_series ha ha₁ 0
  have hK : 0 < K := by dsimp only [K]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨1 / D, 2, 1, 256 / c₁, by positivity, one_pos, ?_⟩
  intro X hn hm hρ L A hL htrial _hsmall s hs hsL p q I J hd hI hJ hdi hdj hli hlj
  have hs₂₅₆ : 256 ≤ s := by
    have h := (div_le_iff₀ hc₁).mp hL
    linarith only [h, hs]
  have hM : X.IsUpperBound (max 0 M) := fun ω z => (hρ ω z).2.trans (le_max_right _ _)
  have hOs := rect_isOs_cellDev hM (le_max_left _ _) htrial hs₂₅₆ hC₀ hG
    (fun u v hlo hhi => hpoint X hn hm hρ L A htrial u v hlo
      (hhi.trans (by linarith only [hsL]))) hd hI hJ hdi hdj hli hlj
  change Cited.IsOs X.P 1 (D * trialQ L A s) (cellDev X I J) at hOs
  have hQ : 0 < trialQ L A s :=
    zero_lt_one.trans_le (rect_trialQ_one_le htrial (by linarith only [hs₂₅₆]))
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hOs.2
  rw [Real.rpow_one, one_div, inv_mul_eq_div, div_div]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (mul_nonneg hD.le hQ.le)

/-- Lemma `cells` (l.195–232, referee repair R2-1): the rectangle estimate at every fixed length
ratio.
-/
theorem lintegral_exp_rectDev_of_trialScale (m M : ℝ) :
    FPPFluctuations.Tube.rectangleEstimate.{u} m M :=
  lintegral_exp_rectDev_of_chain m M (lintegral_exp_chain_le m M)

end FPPFluctuations.Cells
