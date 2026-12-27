/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BersRD
public import LeanPool.MandelbrotLocalConnectivity.BersRB
public import LeanPool.MandelbrotLocalConnectivity.Transport123
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.AnnulusIntegral

/-! # The Bers-Royden bound for the ring definition of quasiconformality

`Centers.Qc K h` says that `h` changes the modulus of a ring domain at most by the factor `K`.
This is proved here for the maps of a holomorphic motion, by the length-area method of Grötzsch,
without
moduli of quadrilaterals.

* `ring_le`: let `h` be a homeomorphism of the plane that is weakly quasisymmetric (`|a - z| ≤ 2
  |b - z|` implies `|h a - h z| ≤ S |h b - h z|`) and whose complex dilatation is at most `k < 1`
  almost
  everywhere. If `h` maps a ring domain of modulus `log R` onto one of modulus `log R'`, then `log
  R' ≤ (1 + k) / (1 - k) · log R`. In the coordinate `w = log z` of the first ring, `h` becomes a
  metrically quasiconformal map `G` of a rectangle into the annulus `1 < |u| < R'`; it is
  absolutely continuous on almost every horizontal line, on which `log |G|` changes by `log R'`.
* `inv_motion`: the inverse of a map `m s` of a motion is the map at the time `s` of another
  motion. So one inequality suffices.
* `motionQc : Transport.MotionQc`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.BersR
open MLC.Near (Schottky)
open MLC.Slod MLC.Gehr
open Function (invFunOn)

/-! ## 1. The length-area inequality on a rectangle -/

/-- the rectangle `0 < Re w < L`, `|Im w| < π` -/
def Rec (L : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 L ∧ w.im ∈ Ioo (-π) π}

lemma Rec_open (L : ℝ) : IsOpen (Rec L) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

lemma ln_mem_Rec {L x y : ℝ} : ln y x ∈ Rec L ↔ x ∈ Ioo 0 L ∧ y ∈ Ioo (-π) π := by simp [Rec]

lemma Rec_volume (L : ℝ) :
    volume (Rec L) = ENNReal.ofReal (2 * π) * ENNReal.ofReal L :=
  by
  rw [← ln_mp.measure_preimage (Rec_open L).measurableSet.nullMeasurableSet]
  have : (fun p : ℝ × ℝ => ln p.1 p.2) ⁻¹' Rec L = Ioo (-π) π ×ˢ Ioo 0 L := by
    ext p; rw [mem_preimage, ln_mem_Rec, mem_prod, and_comm]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, sub_zero];
  congr 2; ring

section
variable {L R' k H : ℝ} {G : ℂ → ℂ}

/-- the density `|∂ₓ G| / |G|` -/
noncomputable def rho (L : ℝ) (G : ℂ → ℂ) : ℂ → ℝ≥0∞ := by
  classical
    exact
    (Rec L).indicator fun w =>
      ENNReal.ofReal (‖fderiv ℝ G w 1‖ / ‖(Rec L).piecewise G (fun _ => 1) w‖)

lemma rho_apply {w : ℂ} (hw : w ∈ Rec L) :
    rho L G w = ENNReal.ofReal (‖fderiv ℝ G w 1‖ / ‖G w‖) := by
  classical rw [rho, indicator_of_mem hw, piecewise_eq_of_mem _ _ _ hw]

lemma rho_meas (hG : ContinuousOn G (Rec L)) : Measurable (rho L G) := by
  classical
  have h1 : Measurable ((Rec L).piecewise G fun _ => 1) :=
    hG.measurable_piecewise continuousOn_const (Rec_open L).measurableSet
  exact
    (((measurable_fderiv_apply_const ℝ G 1).norm.div h1.norm).ennreal_ofReal).indicator
      (Rec_open L).measurableSet

/-- on almost every line the change of `log |G|` is at most the integral of `rho` -/
lemma line_change (hG : MQc (Rec L) G H) (h1 : ∀ w ∈ Rec L, 1 ≤ ‖G w‖) :
    ∀ᵐ y : ℝ,
      y ∈ Ioo (-π) π →
        ∀ a b : ℝ,
          0 < a →
            a ≤ b →
              b < L →
                ENNReal.ofReal |Real.log ‖G (ln y b)‖ - Real.log ‖G (ln y a)‖| ≤
                  ∫⁻ x, rho L G (ln y x) :=
  by
  have hA :
    ∀ᵐ y : ℝ,
      ∀ q : ℚ × ℚ × ℚ,
        (0 : ℝ) < q.2.2 →
          closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ Rec L →
            |y - q.2.1| ≤ q.2.2 →
              AbsolutelyContinuousOnInterval (fun x => G (ln y x)) ((q.1 : ℝ) - q.2.2)
                ((q.1 : ℝ) + q.2.2) :=
    ae_all_iff.2 fun q =>
      by
      by_cases hq : (0 : ℝ) < q.2.2 ∧ closedBall (ln q.2.1 q.1) (3 * (q.2.2 : ℝ)) ⊆ Rec L
      · filter_upwards [hG.ac_line hq.1 hq.2] with y hy _ _ h
        simpa using hy (by simpa using h)
      · exact Eventually.of_forall fun y k1 k2 => absurd ⟨k1, k2⟩ hq
  have hB :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ln p.1 p.2 ∈ Rec L → DifferentiableAt ℝ G (ln p.1 p.2) :=
    ln_mp.quasiMeasurePreserving.ae hG.ae_diff
  filter_upwards [hA, Measure.ae_ae_of_ae_prod hB] with y k1 k2 hy a b ha hab hb
  have hmem : ∀ x ∈ Icc a b, ln y x ∈ Rec L := fun x hx =>
    ln_mem_Rec.2 ⟨⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩, hy⟩
  refine (change_le (u := fun x => Real.log ‖G (ln y x)‖) hab fun x hx => ?_).trans ?_
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Rec_open L) _ (hmem x hx)
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 5 by positivity)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < x + s by linarith)
    obtain ⟨q', p1, p2⟩ := exists_rat_btwn (show y < y + s by linarith)
    have hsub : closedBall (ln q' q) (3 * (s : ℝ)) ⊆ Rec L :=
      by
      refine (fun z hz => hball ?_)
      have h3 :=
        ln_mem (z₀ := ln y x) (s := s) (x := q) (y := q')
          (by rw [ln_re, abs_le]; constructor <;> linarith)
          (by rw [ln_im, abs_le]; constructor <;> linarith)
      rw [mem_closedBall] at hz h3
      rw [mem_ball]
      linarith [dist_triangle z (ln q' q) (ln y x)]
    have hac := k1 (q, q', s) s1 hsub (by rw [abs_le]; constructor <;> linarith)
    refine ⟨q - s, q + s, by linarith, by linarith, ac_log hac fun v hv => h1 _ (hsub ?_)⟩
    rw [uIcc_of_le (by linarith)] at hv
    refine
      closedBall_subset_closedBall (by linarith)
        (ln_mem (z₀ := ln q' q) (s := s)
          (by rw [ln_re, abs_le]; constructor <;> linarith [hv.1, hv.2])
          (by rw [ln_im, abs_le]; constructor <;> linarith))
  · refine
      (setLIntegral_mono_ae' measurableSet_Ioc ?_).trans
        (setLIntegral_le_lintegral (Ioc a b) _)
    filter_upwards [k2] with x hx hxI
    have hxR := hmem x (Ioc_subset_Icc_self hxI)
    have hln : HasDerivAt (ln y) 1 x :=
      by
      have e : ln y = fun x => ofRealCLM x + (y : ℂ) * I := rfl
      rw [e]; simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have h2 := (hx hxR).hasFDerivAt.comp_hasDerivAt x hln
    have h3 := deriv_log_norm h2 (norm_pos_iff.1 (one_pos.trans_le (h1 _ hxR)))
    rw [rho_apply hxR, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h3

/-- **the length-area inequality** -/
lemma length_area (hL : 0 < L) (hR' : 1 < R') (hG : MQc (Rec L) G H) (hm : ∀ w ∈ Rec L,
    G w ∈ Koebe.ann 1 R') (hk0 : 0 ≤ k) (hk1 : k < 1) (hd : ∀ᵐ w : ℂ, w ∈ Rec L → Dil G k w)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlow : ∀ᵐ y : ℝ, y ∈ Ioo (-π) π → ENNReal.ofReal ℓ ≤ ∫⁻ x,
        rho L G (ln y x)) : ℓ ^ 2 ≤ (1 + k) / (1 - k) * L * Real.log R' := by
  have hpi := Real.pi_pos
  have hlR : 0 < Real.log R' := Real.log_pos hR'
  have hk : 0 < 1 - k := by linarith
  set K := (1 + k) / (1 - k)
  have hK : 0 < K := by positivity
  have hmeas := rho_meas hG.cont
  -- from below
  have h1 : ENNReal.ofReal (ℓ * (2 * π)) ≤ ∫⁻ w, rho L G w := by
    rw [← ln_mp.lintegral_comp hmeas, Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × ℝ => rho
        L G (ln p.1 p.2)) (hmeas.comp ln_mp.measurable).aemeasurable]
    calc ENNReal.ofReal (ℓ * (2 * π)) = ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal ℓ := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hℓ.le]; congr 2; ring
      _ ≤ ∫⁻ y in Ioo (-π) π, ∫⁻ x, rho L G (ln y x) := setLIntegral_mono_ae' measurableSet_Ioo hlow
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- the area
  let φ : ℂ → ℝ≥0∞ := fun u => ‖(u ^ (-2 : ℤ) : ℂ)‖ₑ
  have h2 : ∫⁻ w in Rec L, ENNReal.ofReal |(fderiv ℝ G w).det| * φ (G w) ≤ ENNReal.ofReal (2 * π *
      Real.log R') := by
    set s := Rec L ∩ {w | DifferentiableAt ℝ G w}
    have hs : MeasurableSet s := (Rec_open L).measurableSet.inter
        (measurableSet_of_differentiableAt ℝ G)
    have e1 : s =ᵐ[volume] Rec L := by
      filter_upwards [hG.ae_diff] with w hw
      exact ⟨fun h => h.1, fun h => ⟨h, hw h⟩⟩
    rw [← setLIntegral_congr e1, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs (fun
        w hw => hw.2.hasFDerivAt.hasFDerivWithinAt) (hG.inj.mono inter_subset_left) φ]
    have h3 := NoWanderingDomains.SingularIntegral.annulus_lintegral 1 R' one_pos hR'
    rw [div_one] at h3
    rw [← h3]
    refine lintegral_mono_set ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hm w hw.1).1.le, (hm w hw.1).2⟩
  -- from above
  set t := ℓ / L
  have ht : 0 < t := by positivity
  have h3 : ∀ᵐ w : ℂ, w ∈ Rec L → rho L G w ≤ ENNReal.ofReal (1 / (2 * t) * K) * (ENNReal.ofReal
      |(fderiv ℝ G w).det| * φ (G w)) + ENNReal.ofReal (t / 2) := by
    filter_upwards [hd] with w hw hwR
    obtain ⟨a, b, ha, hb, hab⟩ := hw hwR
    have hG0 : 0 < ‖G w‖ := one_pos.trans (hm w hwR).1
    have ha0 := norm_pos_iff.2 ha
    have hdet : (fderiv ℝ G w).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by rw [hab.fderiv, det_wir]
    have hb1 : ‖b‖ ≤ ‖a‖ := hb.trans (mul_le_of_le_one_left ha0.le hk1.le)
    have hdet0 : 0 ≤ ‖a‖ ^ 2 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have hD : ‖fderiv ℝ G w 1‖ ^ 2 ≤ K * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
      have k1 : ‖fderiv ℝ G w 1‖ ≤ ‖a‖ + ‖b‖ := by
        rw [hab.fderiv, wir_apply]; simpa using norm_add_le a b
      have k2 : (‖a‖ + ‖b‖) * (1 - k) ≤ (1 + k) * (‖a‖ - ‖b‖) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      calc ‖fderiv ℝ G w 1‖ ^ 2 * (1 - k) ≤ (‖a‖ + ‖b‖) ^ 2 * (1 - k) := by gcongr
        _ = (‖a‖ + ‖b‖) * ((‖a‖ + ‖b‖) * (1 - k)) := by ring
        _ ≤ (‖a‖ + ‖b‖) * ((1 + k) * (‖a‖ - ‖b‖)) := by gcongr
        _ = _ := by ring
    have hφ : φ (G w) = ENNReal.ofReal (1 / ‖G w‖ ^ 2) := by
      simp only [φ]
      rw [← ofReal_norm, norm_zpow, zpow_neg, one_div]; rfl
    rw [rho_apply hwR, hφ, hdet, abs_of_nonneg hdet0, ← ENNReal.ofReal_mul hdet0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set g := ‖fderiv ℝ G w 1‖ / ‖G w‖
    have hg : g ^ 2 ≤ K * ((‖a‖ ^ 2 - ‖b‖ ^ 2) * (1 / ‖G w‖ ^ 2)) := by
      simp only [g, div_pow]
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hD
        _ = _ := by field_simp
    calc g ≤ 1 / (2 * t) * g ^ 2 + t / 2 := by
          have : 1 / (2 * t) * g ^ 2 + t / 2 - g = (g - t) ^ 2 / (2 * t) := by field_simp; ring
          have h4 : 0 ≤ (g - t) ^ 2 / (2 * t) := by positivity
          linarith
      _ ≤ 1 / (2 * t) * (K * ((‖a‖ ^ 2 - ‖b‖ ^ 2) * (1 / ‖G w‖ ^ 2))) + t / 2 := by gcongr
      _ = _ := by ring
  have h4 : ∫⁻ w, rho L G w ≤ ENNReal.ofReal (1 / (2 * t) * K * (2 * π * Real.log R')
      + t / 2 * (2 * π * L)) := by
    have e1 : ∫⁻ w, rho L G w = ∫⁻ w in Rec L, rho L G w := by
      refine (setLIntegral_eq_of_support_subset ?_).symm
      intro w hw
      by_contra hcon
      exact hw (by rw [rho, indicator_of_notMem hcon])
    rw [e1]
    refine (setLIntegral_mono_ae' (Rec_open L).measurableSet h3).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_const, Rec_volume, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * t) * K)]; gcongr
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h4)
  have h6 : 1 / (2 * t) * K * (2 * π * Real.log R') + t / 2 * (2 * π * L) = π * (K * L * Real.log
      R') / ℓ + π * ℓ := by
    simp only [t]; field_simp
  rw [h6] at h5
  have h7 : π * ℓ ≤ π * (K * L * Real.log R') / ℓ := by linarith
  rw [le_div_iff₀ hℓ] at h7
  refine le_of_mul_le_mul_left ?_ hpi
  linarith

end

/-! ## 2. Ring domains -/

/-- **A weakly quasisymmetric homeomorphism with complex dilatation at most `k` increases the
modulus of a ring domain at most by the factor `(1 + k) / (1 - k)`.** -/
theorem ring_le (h : ℂ ≃ₜ ℂ) {S k : ℝ} (hS : 0 ≤ S) (hq : WQ h S) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hd : ∀ᵐ z : ℂ, Dil h k z) {R R' : ℝ} {e e' : ℂ → ℂ} (hR : 1 < R) (hR' : 1 < R')
    (he : DifferentiableOn ℂ e (Koebe.ann 1 R)) (hei : InjOn e (Koebe.ann 1 R)) (he' :
        DifferentiableOn ℂ e' (Koebe.ann 1 R')) (hei' : InjOn e' (Koebe.ann 1 R'))
    (him : h '' (e '' Koebe.ann 1 R) = e' '' Koebe.ann 1 R') : Real.log R' ≤ (1 + k) / (1 - k)
        * Real.log R := by
  have hL : 0 < Real.log R := Real.log_pos hR
  have hlR : 0 < Real.log R' := Real.log_pos hR'
  set L := Real.log R
  have hoA := Koebe.isOpen_ann 1 R; have hoA' := Koebe.isOpen_ann 1 R'
  obtain ⟨i1, i2⟩ := Two.inv_holo hoA he hei
  obtain ⟨i1', i2'⟩ := Two.inv_holo hoA' he' hei'
  have hW : IsOpen (e' '' Koebe.ann 1 R') := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F :=
      ℂ) hoA' he'.continuousOn hei' rfl
  have hexp : MapsTo exp (Rec L) (Koebe.ann 1 R) := fun w hw => by
    change 1 < ‖exp w‖ ∧ ‖exp w‖ < R
    rw [norm_exp]; exact ⟨Real.one_lt_exp_iff.2 hw.1.1, (Real.lt_log_iff_exp_lt (one_pos.trans
        hR)).1 hw.1.2⟩
  have hhe : ∀ z ∈ Koebe.ann 1 R, h (e z) ∈ e' '' Koebe.ann 1 R' := fun z hz => him ▸
      mem_image_of_mem h (mem_image_of_mem e hz)
  have hhe' : ∀ w ∈ Koebe.ann 1 R', h.symm (e' w) ∈ e '' Koebe.ann 1 R := fun w hw => by
    obtain ⟨p, hp, hpe⟩ : e' w ∈ h '' (e '' Koebe.ann 1 R) := him ▸ mem_image_of_mem e' hw
    rw [← hpe, h.symm_apply_apply]; exact hp
  have hEd : DifferentiableOn ℂ (fun w => e (exp w)) (Rec L) := he.comp
      differentiable_exp.differentiableOn hexp
  have hEi : InjOn (fun w => e (exp w)) (Rec L) := fun w hw w' hw' heq =>
    exp_inj_of_neg_pi_lt_of_le_pi hw.2.1 hw.2.2.le hw'.2.1 hw'.2.2.le (hei (hexp hw) (hexp hw') heq)
  have hPi : InjOn (invFunOn e' (Koebe.ann 1 R')) (e' '' Koebe.ann 1 R') := fun p hp q hq heq =>
      by rw [← (i1' p hp).2, ← (i1' q hq).2, heq]
  have hm : ∀ w ∈ Rec L, h (e (exp w)) ∈ e' '' Koebe.ann 1 R' := fun w hw => hhe _ (hexp hw)
  have hG := comp_mqc h.continuous h.injective hq hS (Rec_open L) hW hEd hEi i2' hPi hm
  have hGd := dil_comp hd (Rec_open L) hW hEd hEi i2' hPi hm
  set F : ℂ → ℂ := fun z => invFunOn e' (Koebe.ann 1 R') (h (e z))
  have hGm : ∀ w ∈ Rec L, F (exp w) ∈ Koebe.ann 1 R' := fun w hw => (i1' _ (hm w hw)).1
  have hFc : ContinuousOn F (Koebe.ann 1 R) := i2'.continuousOn.comp
      (h.continuous.comp_continuousOn he.continuousOn) hhe
  have hJc : ContinuousOn (fun w => invFunOn e (Koebe.ann 1 R) (h.symm (e' w))) (Koebe.ann 1 R')
      := i2.continuousOn.comp (h.symm.continuous.comp_continuousOn he'.continuousOn) hhe'
  have hline := line_change hG fun w hw => (hGm w hw).1.le
  -- the inequality for all numbers below `log R'`
  have key : ∀ ℓ : ℝ, 0 < ℓ → ℓ < Real.log R' → ℓ ^ 2 ≤ (1 + k) / (1 - k) * L * Real.log R' :=
      fun ℓ hℓ hℓR => by
    refine length_area hL hR' hG hGm hk0 hk1 hGd hℓ ?_
    set δ := (Real.log R' - ℓ) / 3
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨r₁, r₂, a1, a2, a3⟩ := ends hR hFc (fun z hz => (i1' _ (hhe z hz)).1)
        hJc (fun w hw => (i1 _ (hhe' w hw)).1)
      (fun w hw => by simp only [F]; rw [(i1 _ (hhe' w hw)).2, h.apply_symm_apply]; exact
          hei'.leftInvOn_invFunOn hw)
      (fun z hz => by simp only [F]; rw [(i1' _ (hhe z hz)).2, h.symm_apply_apply]; exact
          hei.leftInvOn_invFunOn hz)
      (c₁ := Real.exp δ) (c₂ := Real.exp (δ + ℓ)) (Real.one_lt_exp_iff.2 hδ) (Real.exp_lt_exp.2
          (by linarith))
      ((Real.lt_log_iff_exp_lt (one_pos.trans hR')).1 (by simp only [δ]; linarith))
    rw [Real.log_exp, Real.log_exp, add_sub_cancel_left] at a3
    set a := min (Real.log r₁) (L / 2)
    set b := max (Real.log (max r₂ 1)) (L / 2)
    have ha : 0 < a := lt_min (Real.log_pos a1) (by positivity)
    have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
    have hm1 : 0 < max r₂ 1 := one_pos.trans_le (le_max_right _ _)
    have hb : b < L := max_lt (Real.log_lt_log hm1 (max_lt a2 hR)) (by linarith)
    filter_upwards [hline] with y hy hyI
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hy hyI a b ha hab hb)
    have n1 : ∀ x, ‖exp (ln y x)‖ = Real.exp x := fun x => by rw [norm_exp, ln_re]
    refine a3 (exp (ln y a)) (exp (ln y b)) ?_ ?_ ?_ ?_
    · rw [n1]; exact Real.one_lt_exp_iff.2 ha
    · rw [n1]; exact (Real.le_log_iff_exp_le (one_pos.trans a1)).1 (min_le_left _ _)
    · rw [n1]; exact (le_max_left _ _).trans ((Real.log_le_iff_le_exp hm1).1 (le_max_left _ _))
    · rw [n1]; exact (Real.lt_log_iff_exp_lt (one_pos.trans hR)).1 hb
  by_contra hcon
  rw [not_le] at hcon
  have hk : 0 < 1 - k := by linarith
  have h1 : (1 + k) / (1 - k) * L * Real.log R' < Real.log R' ^ 2 := by nlinarith
  obtain ⟨ℓ, l1, l2⟩ := exists_between ((Real.sqrt_lt' hlR).2 h1)
  have hℓ : 0 < ℓ := (Real.sqrt_nonneg _).trans_lt l1
  exact absurd (key ℓ hℓ l2) (not_le.2 ((Real.sqrt_lt' hℓ).1 l1))

/-! ## 3. Holomorphic motions -/

variable {m : ℂ → ℂ → ℂ}

/-- the involution of the disk that exchanges `0` and `s₀` -/
noncomputable def mob (s₀ t : ℂ) : ℂ := (s₀ - t) / (1 - conj s₀ * t)

lemma mob_den {s₀ t : ℂ} (hs : ‖s₀‖ < 1) (ht : t ∈ ball (0 : ℂ) 1) : 1 - conj s₀ * t ≠ 0 :=
  fun e => by
  rw [mem_ball_zero_iff] at ht
  have h1 : ‖conj s₀ * t‖ = 1 := by rw [← sub_eq_zero.1 e, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg s₀, norm_nonneg t]

lemma mob_mem {s₀ t : ℂ} (hs : ‖s₀‖ < 1) (ht : t ∈ ball (0 : ℂ) 1) :
    mob s₀ t ∈ ball (0 : ℂ) 1 :=
  by
  have h0 := norm_pos_iff.2 (mob_den hs ht)
  rw [mem_ball_zero_iff] at ht ⊢
  rw [mob, norm_div, div_lt_one h0]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
  have h1 : ‖1 - conj s₀ * t‖ ^ 2 - ‖s₀ - t‖ ^ 2 = (1 - ‖s₀‖ ^ 2) * (1 - ‖t‖ ^ 2) :=
    by
    simp only [← normSq_eq_norm_sq, normSq_apply]
    simp; ring
  have h2 : 0 < (1 - ‖s₀‖ ^ 2) * (1 - ‖t‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg s₀]) (by nlinarith [norm_nonneg t])
  linarith

/-- **the inverse of a map of a motion is a map of a motion**, at the same time -/
lemma inv_motion (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) {s₀ : ℂ} (hs : ‖s₀‖ < 1)
    (g : ℂ ≃ₜ ℂ) (hg : ∀ z, g z = m s₀ z) :
    IsMot univ (fun t z => m (mob s₀ t) (g.symm z)) ∧
      (∀ s ∈ ball (0 : ℂ) 1, Function.Surjective fun z => m (mob s₀ s) (g.symm z)) ∧
        ∀ z, m (mob s₀ s₀) (g.symm z) = g.symm z :=
  by
  refine
    ⟨⟨fun z _ => ?_, fun z _ => ?_, fun s hs' => ?_⟩, fun s hs' =>
      (hsurj _ (mob_mem hs hs')).comp g.symm.surjective, fun z => ?_⟩
  · simp only [mob, sub_zero, mul_zero, div_one]; rw [← hg, g.apply_symm_apply]
  · refine (h.hol _ trivial).comp (f := mob s₀) ?_ fun t ht => mob_mem hs ht
    exact
      ((differentiableOn_const _).sub differentiableOn_id).fun_div
        ((differentiableOn_const _).sub
          ((differentiableOn_const _).mul differentiableOn_id))
        fun t ht => mob_den hs ht
  · exact fun z _ w _ e => g.symm.injective (h.inj _ (mob_mem hs hs') trivial trivial e)
  · simp only [mob, sub_self, zero_div]; exact h.start _ trivial

lemma motion_ring (hS : Schottky) (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) {s₀ : ℂ} (hs : ‖s₀‖ < 1)
    (g : ℂ ≃ₜ ℂ) (hg : ∀ z, g z = m s₀ z) {R R' : ℝ} {e e' : ℂ → ℂ} (hR : 1 < R)
    (hR' : 1 < R') (he : DifferentiableOn ℂ e (Koebe.ann 1 R))
    (hei : InjOn e (Koebe.ann 1 R)) (he' : DifferentiableOn ℂ e' (Koebe.ann 1 R'))
    (hei' : InjOn e' (Koebe.ann 1 R'))
    (him : g '' (e '' Koebe.ann 1 R) = e' '' Koebe.ann 1 R') :
    Real.log R' ≤ (1 + ‖s₀‖) / (1 - ‖s₀‖) * Real.log R :=
  by
  have hgm : (g : ℂ → ℂ) = m s₀ := funext hg
  obtain ⟨S, hS1, hq⟩ := IsMot.qs hS 2 hs
  refine
    ring_le g (S := S) (by linarith) (fun a b z hbz hab => ?_) (norm_nonneg s₀) hs ?_ hR hR'
      he hei he' hei' him
  · rw [hgm]; exact hq univ m h a trivial b trivial z trivial hbz hab s₀ le_rfl
  · filter_upwards [bers_royden hS h hsurj] with z ⟨α, β, _, _, _, _, k⟩
    obtain ⟨k1, k2, k3⟩ := k s₀ (mem_ball_zero_iff.2 hs)
    exact ⟨α s₀, β s₀, k1, k2, by rw [hgm]; exact k3⟩

/--
**Bers-Royden, for the ring definition of quasiconformality**: the map of a holomorphic motion at
the time `s₀` changes the moduli of ring domains at most by the factor `(1 + |s₀|) / (1 - |s₀|)`.
-/
theorem motion_qc (hS : Schottky) (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) {s₀ : ℂ} (hs : ‖s₀‖ < 1)
    (g : ℂ ≃ₜ ℂ) (hg : ∀ z, g z = m s₀ z) : Centers.Qc ((1 + ‖s₀‖) / (1 - ‖s₀‖)) g :=
  fun R R' e e' hR hR' he hei he' hei' him =>
  by
  obtain ⟨i1, i2, i3⟩ := inv_motion h hsurj hs g hg
  refine
    ⟨motion_ring hS i1 i2 hs g.symm (fun z => (i3 z).symm) hR' hR he' hei' he hei ?_,
      motion_ring hS h hsurj hs g hg hR hR' he hei he' hei' him⟩
  rw [← him, ← image_comp]; simp

/-- **the Bers-Royden bound**: the statement of `MLC/Transport123.lean` -/
theorem motionQc (hS : Schottky) : Transport.MotionQc := fun M s hs =>
  by
  have hs1 : ‖s‖ < 1 := hs.trans_lt (by norm_num)
  have h1 :=
    motion_qc hS (m := fun s z => M.H s z)
      ⟨fun z _ => M.start z, fun z _ => M.hol z, fun s _ => (M.H s).injective.injOn⟩
      (fun s _ => (M.H s).surjective) hs1 (M.H s) fun _ => rfl
  have h2 : (1 + ‖s‖) / (1 - ‖s‖) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  intro R R' e e' hR hR' he hei he' hei' him
  obtain ⟨k1, k2⟩ := h1 R R' e e' hR hR' he hei he' hei' him
  exact
    ⟨k1.trans (mul_le_mul_of_nonneg_right h2 (Real.log_pos hR').le),
      k2.trans (mul_le_mul_of_nonneg_right h2 (Real.log_pos hR).le)⟩

end MLC.BersR
