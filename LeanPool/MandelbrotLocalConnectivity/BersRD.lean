/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TwoCoords
public import LeanPool.MandelbrotLocalConnectivity.BersRA

/-! # The Bers-Royden bound for the ring definition of quasiconformality

`Centers.Qc K h` says that `h` changes the modulus of a ring domain at most by the factor `K`.
This is proved here for the maps of a holomorphic motion, by the length-area method of Grötzsch,
without
moduli of quadrilaterals.

This file: conformal changes of coordinates (`comp_mqc`, `dil_comp`), the behaviour of a
homeomorphism of round annuli at the ends (`ends`), and absolutely continuous functions on long
segments
(`change_le`). The theorems are in `MLC/BersRE.lean`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.BersR
open MLC.Near (Schottky)
open MLC.Slod MLC.Gehr
open Function (invFunOn)

/-! ## 1. Conformal changes of coordinates -/

lemma near_deriv {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d z) (hd : d ≠ 0) :
    ∀ᶠ w in 𝓝 z, 2 / 3 * ‖d‖ * ‖w - z‖ ≤ ‖f w - f z‖ ∧ ‖f w - f z‖ ≤ 4 / 3 * ‖d‖ * ‖w - z‖ := by
  have h1 := (hasDerivAt_iff_isLittleO.1 h).def (show 0 < ‖d‖ / 3 by positivity)
  filter_upwards [h1] with w hw
  rw [smul_eq_mul] at hw
  have h2 : ‖(w - z) * d‖ = ‖d‖ * ‖w - z‖ := by rw [norm_mul, mul_comm]
  have h3 := norm_sub_norm_le ((w - z) * d) (f w - f z)
  have h4 := norm_sub_norm_le (f w - f z) ((w - z) * d)
  rw [norm_sub_rev ((w - z) * d), h2] at h3
  rw [h2] at h4
  constructor <;> linarith

/-- weak quasisymmetry with the ratio `2` -/
def WQ (h : ℂ → ℂ) (S : ℝ) : Prop :=
  ∀ a b z : ℂ, b ≠ z → ‖a - z‖ ≤ 2 * ‖b - z‖ → ‖h a - h z‖ ≤ S * ‖h b - h z‖

/-- a weakly quasisymmetric map between conformal coordinates is metrically quasiconformal
-/
lemma comp_mqc {h : ℂ → ℂ} {S : ℝ} (hc : Continuous h) (hi : Function.Injective h)
    (hq : WQ h S) (hS : 0 ≤ S) {N W : Set ℂ} (hN : IsOpen N) (hW : IsOpen W) {E P : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E N) (hEi : InjOn E N) (hP : DifferentiableOn ℂ P W)
    (hPi : InjOn P W) (hm : ∀ w ∈ N, h (E w) ∈ W) : MQc N (fun w => P (h (E w))) (2 * S)
    where
  isOpen := hN
  cont := hP.continuousOn.comp (hc.comp_continuousOn hE.continuousOn) hm
  inj := fun z hz w hw e => hEi hz hw (hi (hPi (hm z hz) (hm w hw) e))
  met := fun z hz =>
    by
    have e1 := (hE.differentiableAt (hN.mem_nhds hz)).hasDerivAt
    have p1 := (hP.differentiableAt (hW.mem_nhds (hm z hz))).hasDerivAt
    have hE0 := Koebe.deriv_ne_zero_of_injOn hN hE hEi hz
    have hP0 := Koebe.deriv_ne_zero_of_injOn hW hP hPi (hm z hz)
    have k1 := near_deriv e1 hE0
    have k2 := (hc.continuousAt.comp e1.continuousAt).eventually (near_deriv p1 hP0)
    obtain ⟨δ, hδ, k3⟩ := Metric.eventually_nhds_iff.1 (k1.and k2)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr a b ha hb
    obtain ⟨⟨-, a2⟩, -, a4⟩ := k3 (y := a) (by rw [ha]; exact hr.2)
    obtain ⟨⟨b1, -⟩, b3, -⟩ := k3 (y := b) (by rw [hb]; exact hr.2)
    simp only [Function.comp] at a4 b3
    rw [dist_eq_norm] at ha hb
    rw [ha] at a2; rw [hb] at b1
    have hEn := norm_pos_iff.2 hE0
    have hr0 := hr.1
    have k4 :=
      hq (E a) (E b) (E z)
        (fun e => by
          rw [e, sub_self, norm_zero] at b1
          exact absurd b1 (not_le.2 (by positivity)))
        (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ _ := a4
      _ ≤ 4 / 3 * ‖deriv P (h (E z))‖ * (S * ‖h (E b) - h (E z)‖) := by gcongr
      _ = 2 * S * (2 / 3 * ‖deriv P (h (E z))‖ * ‖h (E b) - h (E z)‖) := by ring
      _ ≤ _ := by gcongr

/-- the complex dilatation is at most `k` at `z` -/
def Dil (h : ℂ → ℂ) (k : ℝ) (z : ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ‖b‖ ≤ k * ‖a‖ ∧ HasFDerivAt h (wir a b) z

lemma dil_comp {h : ℂ → ℂ} {k : ℝ} (hd : ∀ᵐ z : ℂ, Dil h k z) {N W : Set ℂ} (hN : IsOpen N)
    (hW : IsOpen W) {E P : ℂ → ℂ} (hE : DifferentiableOn ℂ E N) (hEi : InjOn E N)
    (hP : DifferentiableOn ℂ P W) (hPi : InjOn P W) (hm : ∀ w ∈ N, h (E w) ∈ W) :
    ∀ᵐ w : ℂ, w ∈ N → Dil (fun w => P (h (E w))) k w :=
  by
  obtain ⟨h1, h2⟩ := Two.inv_holo hN hE hEi
  have h3 : volume (invFunOn E N '' ({z | ¬Dil h k z} ∩ E '' N)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((h2.restrictScalars ℝ).mono inter_subset_right)
      (measure_mono_null inter_subset_left (ae_iff.1 hd))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with w hw hwN
  have h4 : Dil h k (E w) := by
    by_contra hcon
    exact hw ⟨E w, ⟨hcon, mem_image_of_mem E hwN⟩, hEi.leftInvOn_invFunOn hwN⟩
  obtain ⟨a, b, ha, hb, hab⟩ := h4
  have e1 := (hE.differentiableAt (hN.mem_nhds hwN)).hasDerivAt
  have p1 := (hP.differentiableAt (hW.mem_nhds (hm w hwN))).hasDerivAt
  have hE0 := Koebe.deriv_ne_zero_of_injOn hN hE hEi hwN
  have hP0 := Koebe.deriv_ne_zero_of_injOn hW hP hPi (hm w hwN)
  set d := deriv E w
  set p := deriv P (h (E w))
  refine ⟨p * a * d, p * b * conj d, mul_ne_zero (mul_ne_zero hP0 ha) hE0, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    calc
      ‖p‖ * ‖b‖ * ‖d‖ ≤ ‖p‖ * (k * ‖a‖) * ‖d‖ := by gcongr
      _ = _ := by ring
  · have h5 :=
      (p1.hasFDerivAt.restrictScalars ℝ).comp w
        (hab.comp w (e1.hasFDerivAt.restrictScalars ℝ))
    refine h5.congr_fderiv ?_
    ext v
    simp [wir_apply]; ring

/-! ## 2. The ends of the annulus -/

lemma ann_conn (P : ℝ → Prop) (hP : Convex ℝ {x | P x}) :
    IsPreconnected (exp '' {w : ℂ | P w.re}) :=
  ((hP.is_linear_preimage (f := fun w : ℂ => w.re)
          ⟨fun _ _ => rfl, fun c w => by simp⟩).isPreconnected).image
    _ continuous_exp.continuousOn

lemma side {X : Set ℂ} (hX : IsPreconnected X) {F : ℂ → ℂ} (hF : ContinuousOn F X) {c : ℝ}
    (h : ∀ z ∈ X, ‖F z‖ ≠ c) : (∀ z ∈ X, ‖F z‖ < c) ∨ ∀ z ∈ X, c < ‖F z‖ :=
  by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨z, hz, h1⟩, w, hw, h2⟩ := hcon
  obtain ⟨v, hv, h3⟩ := hX.intermediate_value hw hz hF.norm ⟨h2, h1⟩
  exact h v hv h3

section ends
variable {R R' : ℝ} {F J : ℂ → ℂ} (hR : 1 < R) (hF : ContinuousOn F (Koebe.ann 1 R))
  (hFm : MapsTo F (Koebe.ann 1 R) (Koebe.ann 1 R')) (hJ : ContinuousOn J (Koebe.ann 1 R'))
  (hJm : MapsTo J (Koebe.ann 1 R') (Koebe.ann 1 R))
  (hFJ : ∀ w ∈ Koebe.ann 1 R', F (J w) = w) (hJF : ∀ z ∈ Koebe.ann 1 R, J (F z) = z)
include hR hF hFm hJ hJm hFJ hJF

lemma ends_one {c : ℝ} (hc : c ∈ Ioo 1 R') :
    ∃ r₁ r₂ : ℝ,
      1 < r₁ ∧
        r₁ < r₂ ∧
          r₂ < R ∧
            (((∀ z, 1 < ‖z‖ → ‖z‖ ≤ r₁ → ‖F z‖ < c) ∧ ∀ z, r₂ ≤ ‖z‖ → ‖z‖ < R → c < ‖F z‖) ∨
              ((∀ z, 1 < ‖z‖ → ‖z‖ ≤ r₁ → c < ‖F z‖) ∧
                ∀ z, r₂ ≤ ‖z‖ → ‖z‖ < R → ‖F z‖ < c)) :=
  by
  have hc0 : 0 < c := one_pos.trans hc.1
  have hsph : sphere (0 : ℂ) c ⊆ Koebe.ann 1 R' := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw;
    exact ⟨by rw [hw]; exact hc.1, by rw [hw]; exact hc.2⟩
  have hK : IsCompact (J '' sphere (0 : ℂ) c) :=
    (isCompact_sphere _ _).image_of_continuousOn (hJ.mono hsph)
  have hKn : (J '' sphere (0 : ℂ) c).Nonempty :=
    (NormedSpace.sphere_nonempty.2 hc0.le).image _
  have hKs : J '' sphere (0 : ℂ) c ⊆ Koebe.ann 1 R :=
    image_subset_iff.2 fun w hw => hJm (hsph hw)
  obtain ⟨p, hp, hpm⟩ := hK.exists_isMinOn hKn continuous_norm.continuousOn
  obtain ⟨q, hq, hqm⟩ := hK.exists_isMaxOn hKn continuous_norm.continuousOn
  obtain ⟨r₁, a1, a2⟩ := exists_between (hKs hp).1
  obtain ⟨r₂, b1, b2⟩ := exists_between (hKs hq).2
  have hne : ∀ z ∈ Koebe.ann 1 R, ‖F z‖ = c → r₁ < ‖z‖ ∧ ‖z‖ < r₂ := fun z hz e =>
    by
    have h1 : z ∈ J '' sphere (0 : ℂ) c :=
      ⟨F z, by rw [mem_sphere_zero_iff_norm]; exact e, hJF z hz⟩
    exact ⟨a2.trans_le (hpm h1), (hqm h1).trans_lt b1⟩
  have h12 : r₁ < r₂ := a2.trans_le ((hpm hq).trans b1.le)
  have hr1 : r₁ < R := h12.trans b2
  have hr2 : 1 < r₂ := a1.trans h12
  have hlog :
    ∀ z : ℂ, z ≠ 0 → exp (Complex.log z) = z ∧ (Complex.log z).re = Real.log ‖z‖ :=
    fun z hz => ⟨exp_log hz, log_re z⟩
  have c1 : IsPreconnected {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ r₁} :=
    by
    have : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ r₁} = exp '' {w : ℂ | w.re ∈ Ioc 0 (Real.log r₁)} :=
      by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        have hz : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
        exact
          ⟨Complex.log z, by
            rw [mem_ofPred_eq, (hlog z hz).2]
            exact ⟨Real.log_pos h1, Real.log_le_log (one_pos.trans h1) h2⟩, (hlog z hz).1⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        rw [mem_ofPred_eq, norm_exp];
        exact ⟨Real.one_lt_exp_iff.2 h1, (Real.le_log_iff_exp_le (one_pos.trans a1)).1 h2⟩
    rw [this]; exact ann_conn (fun x => x ∈ Ioc 0 (Real.log r₁)) (convex_Ioc _ _)
  have c2 : IsPreconnected {z : ℂ | r₂ ≤ ‖z‖ ∧ ‖z‖ < R} :=
    by
    have hr20 : 0 < r₂ := one_pos.trans hr2
    have :
      {z : ℂ | r₂ ≤ ‖z‖ ∧ ‖z‖ < R} =
        exp '' {w : ℂ | w.re ∈ Ico (Real.log r₂) (Real.log R)} :=
      by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        have hz : z ≠ 0 := norm_pos_iff.1 (hr20.trans_le h1)
        exact
          ⟨Complex.log z, by
            rw [mem_ofPred_eq, (hlog z hz).2]
            exact ⟨Real.log_le_log hr20 h1, Real.log_lt_log (hr20.trans_le h1) h2⟩,
            (hlog z hz).1⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        rw [mem_ofPred_eq, norm_exp];
        exact
          ⟨(Real.log_le_iff_le_exp hr20).1 h1,
            (Real.lt_log_iff_exp_lt (one_pos.trans hR)).1 h2⟩
    rw [this]; exact ann_conn (fun x => x ∈ Ico (Real.log r₂) (Real.log R)) (convex_Ico _ _)
  have s1 : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ r₁} ⊆ Koebe.ann 1 R := fun z hz =>
    ⟨hz.1, hz.2.trans_lt hr1⟩
  have s2 : {z : ℂ | r₂ ≤ ‖z‖ ∧ ‖z‖ < R} ⊆ Koebe.ann 1 R := fun z hz =>
    ⟨hr2.trans_le hz.1, hz.2⟩
  have d1 :=
    side c1 (hF.mono s1) (c := c) fun z hz e => absurd hz.2 (not_le.2 (hne z (s1 hz) e).1)
  have d2 :=
    side c2 (hF.mono s2) (c := c) fun z hz e =>
      absurd hz.1
        (not_le.2 (hne z (s2 hz) e).2)
  -- The middle part is compact.
  have hC : IsCompact {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} :=
    by
    refine
      (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact hz.2
  have hCs : {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} ⊆ Koebe.ann 1 R := fun z hz =>
    ⟨a1.trans_le hz.1, hz.2.trans_lt b2⟩
  have hCn : {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}.Nonempty :=
    ⟨(r₁ : ℂ), by
      rw [mem_ofPred_eq, norm_real, Real.norm_of_nonneg (one_pos.trans a1).le]
      exact ⟨le_rfl, h12.le⟩⟩
  have pt : ∀ t : ℝ, t ∈ Ioo 1 R' → ∃ z ∈ Koebe.ann 1 R, ‖F z‖ = t := fun t ht =>
    by
    have h1 : (t : ℂ) ∈ Koebe.ann 1 R' :=
      by
      change 1 < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < R'
      rw [norm_real, Real.norm_of_nonneg (one_pos.trans ht.1).le]; exact ht
    exact
      ⟨J t, hJm h1, by
        rw [hFJ _ h1, norm_real, Real.norm_of_nonneg (one_pos.trans ht.1).le]⟩
  have tri :
    ∀ z ∈ Koebe.ann 1 R,
      (1 < ‖z‖ ∧ ‖z‖ ≤ r₁) ∨ (r₂ ≤ ‖z‖ ∧ ‖z‖ < R) ∨ (r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂) :=
    fun z hz => by
    rcases le_total ‖z‖ r₁ with h | h
    · exact Or.inl ⟨hz.1, h⟩
    · rcases le_total ‖z‖ r₂ with h' | h'
      · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h', hz.2⟩)
  refine ⟨r₁, r₂, a1, h12, b2, ?_⟩
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
  · exfalso
    obtain ⟨v, hv, hvm⟩ := hC.exists_isMaxOn hCn (hF.mono hCs).norm
    obtain ⟨t, t1, t2⟩ := exists_between (max_lt hc.2 (hFm (hCs hv)).2)
    obtain ⟨z, hz, h1⟩ := pt t ⟨hc.1.trans ((le_max_left _ _).trans_lt t1), t2⟩
    rcases tri z hz with h | h | h
    · have := d1 z h; have := le_max_left c ‖F v‖; linarith
    · have := d2 z h; have := le_max_left c ‖F v‖; linarith
    · have h2 : ‖F z‖ ≤ ‖F v‖ := hvm h
      have := le_max_right c ‖F v‖; linarith
  · exact Or.inl ⟨fun z h1 h2 => d1 z ⟨h1, h2⟩, fun z h1 h2 => d2 z ⟨h1, h2⟩⟩
  · exact Or.inr ⟨fun z h1 h2 => d1 z ⟨h1, h2⟩, fun z h1 h2 => d2 z ⟨h1, h2⟩⟩
  · exfalso
    obtain ⟨v, hv, hvm⟩ := hC.exists_isMinOn hCn (hF.mono hCs).norm
    obtain ⟨t, t1, t2⟩ := exists_between (lt_min hc.1 (hFm (hCs hv)).1)
    obtain ⟨z, hz, h1⟩ := pt t ⟨t1, (t2.trans_le (min_le_left _ _)).trans hc.2⟩
    rcases tri z hz with h | h | h
    · have := d1 z h; have := min_le_left c ‖F v‖; linarith
    · have := d2 z h; have := min_le_left c ‖F v‖; linarith
    · have h2 : ‖F v‖ ≤ ‖F z‖ := hvm h
      have := min_le_right c ‖F v‖; linarith

/-- between the two ends of the annulus `log |F|` changes by almost `log R'` -/
lemma ends {c₁ c₂ : ℝ} (h1 : 1 < c₁) (h12 : c₁ < c₂) (h2 : c₂ < R') :
    ∃ r₁ r₂ : ℝ,
      1 < r₁ ∧
        r₂ < R ∧
          ∀ z w : ℂ,
            1 < ‖z‖ →
              ‖z‖ ≤ r₁ →
                r₂ ≤ ‖w‖ →
                  ‖w‖ < R → Real.log c₂ - Real.log c₁ ≤ |Real.log ‖F w‖ - Real.log ‖F z‖| :=
  by
  obtain ⟨p₁, p₂, a1, a0, a2, a3⟩ := ends_one hR hF hFm hJ hJm hFJ hJF ⟨h1, h12.trans h2⟩
  obtain ⟨q₁, q₂, b1, b0, b2, b3⟩ := ends_one hR hF hFm hJ hJm hFJ hJF ⟨h1.trans h12, h2⟩
  have hc1 : 0 < c₁ := one_pos.trans h1
  have hc2 : 0 < c₂ := hc1.trans h12
  refine ⟨min p₁ q₁, max p₂ q₂, lt_min a1 b1, max_lt a2 b2, fun z w z1 z2 w1 w2 => ?_⟩
  have zp := z2.trans (min_le_left p₁ q₁); have zq := z2.trans (min_le_right p₁ q₁)
  have wp := (le_max_left p₂ q₂).trans w1; have wq := (le_max_right p₂ q₂).trans w1
  rcases a3 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;> rcases b3 with ⟨b3, b4⟩ | ⟨b3, b4⟩
  · have i1 := a3 z z1 zp; have i2 := b4 w wq w2
    have hz : 0 < ‖F z‖ := one_pos.trans (hFm ⟨z1, zp.trans_lt (a0.trans a2)⟩).1
    have l1 := Real.log_lt_log hz i1; have l2 := Real.log_lt_log hc2 i2
    exact le_trans (by linarith) (le_abs_self _)
  · exact absurd ((a3 z z1 zp).trans h12) (not_lt.2 (b3 z z1 zq).le)
  · exact absurd ((a4 w wp w2).trans h12) (not_lt.2 (b4 w wq w2).le)
  · have i1 := b3 z z1 zq; have i2 := a4 w wp w2
    have hw : 0 < ‖F w‖ := one_pos.trans (hFm ⟨(a1.trans a0).trans_le wp, w2⟩).1
    have l1 := Real.log_lt_log hw i2; have l2 := Real.log_lt_log hc2 i1
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

end ends

/-! ## 3. Absolute continuity on long segments -/

/-- the change of a function that is locally absolutely continuous on a segment -/
lemma change_le {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ p q : ℝ, p < x ∧ x < q ∧ AbsolutelyContinuousOnInterval u p q) :
    ENNReal.ofReal |u b - u a| ≤ ∫⁻ x in Ioc a b, ‖deriv u x‖ₑ :=
  by
  choose! p q hp hq hac using h
  obtain ⟨t, t0, tm, ⟨m, hm⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab (c := fun x : Icc a b =>
      Subtype.val ⁻¹' Ioo (p x) (q x)) (fun x => isOpen_Ioo.preimage continuous_subtypeVal)
      fun x _ => mem_iUnion.2 ⟨x, hp x x.property, hq x x.property⟩
  have key : ∀ n, ENNReal.ofReal |u (t n) - u a| ≤ ∫⁻ x in Ioc a (t n : ℝ), ‖deriv u x‖ₑ :=
    fun n => by
    induction n with
    | zero => rw [t0]; simp
    | succ n ih =>
      have h1 : a ≤ (t n : ℝ) := (t n).property.1
      have h2 : (t n : ℝ) ≤ t (n + 1) := tm n.le_succ
      obtain ⟨x, hx⟩ := ht n
      have e1 : (t n : ℝ) ∈ Ioo (p x) (q x) := hx ⟨le_rfl, tm n.le_succ⟩
      have e2 : (t (n + 1) : ℝ) ∈ Ioo (p x) (q x) := hx ⟨tm n.le_succ, le_rfl⟩
      have h3 : AbsolutelyContinuousOnInterval u (t n) (t (n + 1)) := (hac x x.property).mono (by
        rw [uIcc_of_le h2, uIcc_of_le ((hp x x.property).trans (hq x x.property)).le];
            exact Icc_subset_Icc e1.1.le e2.2.le)
      have h4 :
        ENNReal.ofReal |u (t (n + 1)) - u (t n)| ≤
          ∫⁻ x in Ioc (t n : ℝ) (t (n + 1)), ‖deriv u x‖ₑ :=
        by
        rw [← h3.integral_deriv_eq_sub, intervalIntegral.integral_of_le h2, ←
          Real.eNorm_eq_ofReal_abs]
        exact eNorm_integral_le_lintegral_eNorm _
      rw [← Ioc_union_Ioc_eq_Ioc h1 h2,
        lintegral_union measurableSet_Ioc
          (Set.disjoint_left.2
            fun y (hy : y ∈ Ioc a (t n : ℝ)) (hy' : y ∈ Ioc (t n : ℝ) (t (n + 1))) =>
            absurd hy.2 (not_le.2 hy'.1))]
      refine le_trans ?_ (add_le_add ih h4)
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_add_le (u (t n) - u a) (u (t (n + 1)) - u (t n))
      rwa [show u (t n) - u a + (u (t (n + 1)) - u (t n)) = u (t (n + 1)) - u a by ring] at
        this
  have := key m
  rwa [hm m le_rfl] at this

lemma abs_log_sub {p q : ℂ} (hp : 1 ≤ ‖p‖) (hq : 1 ≤ ‖q‖) :
    |Real.log ‖p‖ - Real.log ‖q‖| ≤ ‖p - q‖ :=
  by
  have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.log x - Real.log y ≤ |x - y| :=
    fun x y hx hy => by
    have hy0 : 0 < y := one_pos.trans_le hy
    rw [← Real.log_div (one_pos.trans_le hx).ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy)
  refine (abs_sub_le_iff.2 ⟨key _ _ hp hq, ?_⟩).trans (abs_norm_sub_norm_le p q)
  rw [abs_sub_comm]; exact key _ _ hq hp

lemma ac_log {g : ℝ → ℂ} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h1 : ∀ x ∈ uIcc a b, 1 ≤ ‖g x‖) :
    AbsolutelyContinuousOnInterval (fun x => Real.log ‖g x‖) a b :=
  by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h2⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlt => (Finset.sum_le_sum fun i hi => ?_).trans_lt (h2 E hE hlt)⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_log_sub (h1 _ (hE.1 i hi).1) (h1 _ (hE.1 i hi).2)

lemma deriv_log_norm {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) (h0 : g x ≠ 0) :
    ‖deriv (fun x => Real.log ‖g x‖) x‖ ≤ ‖g'‖ / ‖g x‖ :=
  by
  have hn := norm_pos_iff.2 h0
  have h1 := (hg.norm_sq.log (by positivity)).const_mul (1 / 2 : ℝ)
  have e : (fun x => Real.log ‖g x‖) = fun x => (1 / 2 : ℝ) * Real.log (‖g x‖ ^ 2) := by
    funext x; rw [Real.log_pow]; push_cast; ring
  have h2 := abs_real_inner_le_norm (g x) g'
  have h3 :
    (1 / 2 : ℝ) * (2 * inner ℝ (g x) g' / ‖g x‖ ^ 2) = inner ℝ (g x) g' / ‖g x‖ ^ 2 := by
    ring
  rw [e, h1.deriv, h3, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < ‖g x‖ ^ 2)]
  calc
    _ ≤ ‖g x‖ * ‖g'‖ / ‖g x‖ ^ 2 := by gcongr
    _ = _ := by field_simp

end MLC.BersR
