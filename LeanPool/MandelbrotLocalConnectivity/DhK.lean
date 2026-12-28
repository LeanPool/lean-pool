/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhJ
public import LeanPool.MandelbrotLocalConnectivity.LyItf

/-! # Weak limits of invariant coefficients: the statement `Ly.WeakLim`

`inv_loc`: invariance in the limit, on a disk on which the maps are injective. By `chain`, `∫ ν(h)
conj h' φ = - ∫ (Pν)(h) ∂Barφ`, and the right side is continuous for locally uniform convergence
of `Pν` and `h`. `weakLim : Ly.WeakLim`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace MLC.Dh
open MLC.BersR MLC.Mr MLC.Str NoWanderingDomains

variable {C R : ℝ}

/-- a holomorphic function on a disk whose derivative is near a constant is injective -/
lemma inj_ball {h : ℂ → ℂ} {z₀ c : ℂ} {r : ℝ} (hc : c ≠ 0)
    (hd : DifferentiableOn ℂ h (ball z₀ r))
    (hb : ∀ z ∈ ball z₀ r, ‖deriv h z - c‖ ≤ ‖c‖ / 2) : InjOn h (ball z₀ r) :=
  by
  intro x hx y hy e
  have h1 :=
    (convex_ball z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun z =>
      h z - c * z) (f' := fun z => deriv h z - c) (C := ‖c‖ / 2)
      (fun z hz =>
        (((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub
                ((hasDerivAt_id z).const_mul c)).congr_deriv
            (by simp)).hasDerivWithinAt)
      hb hx hy
  have h2 : h y - c * y - (h x - c * x) = -(c * (y - x)) := by rw [e]; ring
  rw [h2, norm_neg, norm_mul] at h1
  have h3 := norm_pos_iff.2 hc
  have h4 : ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h4)).symm

/-- **invariance in the limit**, on a disk -/
theorem inv_loc {ν h : ℕ → ℂ → ℂ} {ω g : ℂ → ℂ} {B : Set ℂ} {m : ℝ} (hB : IsOpen B)
    (hBf : volume B < ⊤) (H : ∀ n, Bm (ν n) C R) (H' : Bm ω C R)
    (hw : ∀ Φ : ℂ → ℂ, Integrable Φ → Tendsto (fun n => ∫ z, ν n z * Φ z) atTop (𝓝 (∫ z,
        ω z * Φ z))) (hd : ∀ n, DifferentiableOn ℂ (h n) B) (hg : DifferentiableOn ℂ g B)
    (hl : TendstoLocallyUniformlyOn h g atTop B) (hi : ∀ᶠ n in atTop, InjOn (h n) B)
        (hgi : InjOn g B) (hm : ∀ᶠ n in atTop, ∀ z ∈ B, ‖deriv (h n) z‖ ≤ m) (hgm : ∀ z ∈ B,
        ‖deriv g z‖ ≤ m)
    (hinv : ∀ n, ∀ᵐ z, z ∈ B → ν n (h n z) * conj (deriv (h n) z) = ν n z * deriv (h n) z) : ∀ᵐ z,
        z ∈ B → ω (g z) * conj (deriv g z) - ω z * deriv g z = 0 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H'.bd 0)
  have hBm := hB.measurableSet
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have cd : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f B → AEStronglyMeasurable (deriv f)
      (volume.restrict B) := fun hf => (hf.deriv hB).continuousOn.aestronglyMeasurable hBm
  have mc : ∀ {f u : ℂ → ℂ}, DifferentiableOn ℂ f B → Measurable u → AEStronglyMeasurable (fun z
      => u (f z)) (volume.restrict B) := fun hf hu => (hu.comp_aemeasurable
      (hf.continuousOn.aemeasurable hBm)).aestronglyMeasurable
  have i1 : IntegrableOn (fun z => ω (g z) * conj (deriv g z)) B := by
    refine Integrable.of_bound (C := C * m) ((mc hg H'.meas).mul
        (continuous_conj.comp_aestronglyMeasurable (cd hg))) ((ae_restrict_iff' hBm).2 (.of_forall
        fun z hz => ?_))
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (H'.bd _) (hgm z hz) (norm_nonneg _) hC
  have i2 : IntegrableOn (fun z => ω z * deriv g z) B := by
    refine Integrable.of_bound (C := C * m) (H'.meas.aestronglyMeasurable.mul (cd hg))
        ((ae_restrict_iff' hBm).2 (.of_forall fun z hz => ?_))
    rw [norm_mul]; exact mul_le_mul (H'.bd _) (hgm z hz) (norm_nonneg _) hC
  refine hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero (i1.sub i2).locallyIntegrableOn fun ψ hψ
      hψc hψs => ?_
  set φ : ℂ → ℂ := fun z => (ψ z : ℂ) with hφ
  have hφd : ContDiff ℝ 1 φ := (ofRealCLM.contDiff.comp hψ).of_le (by exact_mod_cast le_top)
  have hφs : tsupport φ ⊆ tsupport ψ := closure_mono fun z hz => by
    rw [Function.mem_support] at hz ⊢; exact fun h => hz (by rw [hφ]; simp [h])
  have hφc : HasCompactSupport φ := hψc.of_isClosed_subset (isClosed_tsupport _) hφs
  have hφB := hφs.trans hψs
  have hφ0 : ∀ z ∉ B, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφB h)
  have hdφ0 : ∀ z ∉ B, dzbar φ z = 0 := fun z hz => dzbar_supp fun h => hz (hφB h)
  obtain ⟨Cφ, hCφ⟩ := hφd.continuous.bounded_above_of_compact_support hφc
  obtain ⟨_, _, hdφ⟩ := bm_of (dzbar_cont hφd) (hφc.mono' fun z hz => by
      by_contra h1; exact hz (dzbar_supp h1))
  have hφi : Integrable φ := hφd.continuous.integrable_of_hasCompactSupport hφc
  have rst : ∀ u : ℂ → ℂ, (∀ z ∉ B, u z = 0) → ∫ z in B, u z = ∫ z, u z := fun u hu =>
      setIntegral_eq_integral_of_forall_compl_eq_zero hu
  have hcau := cau H H' hw
  obtain ⟨M₀, hM₀, hMb⟩ := norm_cauchyTransform_le_of_memLp_support (p := 4) (R := R)
      (by norm_num) (by norm_num)
  obtain ⟨V, hV, hVb⟩ := lp_bd (p := 4) R
  have hMb' : ∀ u, Bm u C R → ∀ z, ‖cauchyTransform u z‖ ≤ M₀ * (C * V) := fun u hu z =>
    (hMb u (hu.memLp 4) hu.supp z).trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (hVb _ _ hu.meas hu.bd hu.supp).2) hM₀)
  have hld : TendstoLocallyUniformlyOn (fun n => deriv (h n)) (deriv g) atTop B :=
      hl.deriv (.of_forall hd) hB
  -- the left side
  have l1 : Tendsto (fun n => ∫ z in B, cauchyTransform (ν n) (h n z) * dzbar φ z)
      atTop (𝓝 (∫ z in B, cauchyTransform ω (g z) * dzbar φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => M₀ * (C * V) * ‖dzbar φ z‖)
        (fun n => (mc (hd n) (H n).cont.measurable).mul hdφ.meas.aestronglyMeasurable)
        (hdφ.int.norm.const_mul _).restrict
      (fun n => .of_forall fun z => by rw [norm_mul]; exact
              mul_le_mul_of_nonneg_right (hMb' _ (H n) _) (norm_nonneg _))
              ((ae_restrict_iff' hBm).2 (.of_forall fun z hz => ?_))
    exact (hcau.tendsto_comp H'.cont.continuousAt (hl.tendsto_at hz)).mul_const _
  have l2 : Tendsto (fun n => ∫ z in B, ν n (h n z) * conj (deriv (h n) z) * φ z)
      atTop (𝓝 (∫ z in B, ω (g z) * conj (deriv g z) * φ z)) := by
    have e1 : ∀ u f : ℂ → ℂ, Bm u C R → DifferentiableOn ℂ f B → InjOn f B → ∫ z in B, u (f z)
        * conj (deriv f z) * φ z = -∫ z in B, cauchyTransform u (f z) * dzbar φ z :=
        fun u f hu hf hfi => by
      rw [rst _ fun z hz => by rw [hφ0 z hz, mul_zero], rst _ fun z hz => by rw [hdφ0 z hz,
          mul_zero]]
      exact chain hu hB hf hfi hφd hφc hφB
    rw [e1 ω g H' hg hgi]
    refine l1.neg.congr' ?_
    filter_upwards [hi] with n hn using (e1 _ _ (H n) (hd n) hn).symm
  -- the right side
  have r1 : Tendsto (fun n => ∫ z in B, ν n z * (deriv g z * φ z)) atTop (𝓝 (∫ z in B,
      ω z * (deriv g z * φ z))) := by
    have e1 : ∀ u : ℂ → ℂ, ∫ z in B, u z * (deriv g z * φ z) = ∫ z, u z * (deriv g z * φ z) :=
        fun u => rst _ fun z hz => by rw [hφ0 z hz, mul_zero, mul_zero]
    simp only [e1]
    refine hw _ ?_
    have h1 : IntegrableOn (fun z => deriv g z * φ z) B := hφi.restrict.bdd_mul (c := m) (cd hg)
        ((ae_restrict_iff' hBm).2 (.of_forall hgm))
    exact (integrableOn_iff_integrable_of_support_subset fun z hz => by by_contra h2; exact hz (by
        dsimp only; rw [hφ0 z h2, mul_zero])).1 h1
  have r2 : Tendsto (fun n => ∫ z in B, ν n z * ((deriv (h n) z - deriv g z) * φ z)) atTop (𝓝 0)
      := by
    have e0 : (0 : ℂ) = ∫ z in B, (0 : ℂ) := by simp
    rw [e0]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ((m + m) * ‖φ z‖))
        (.of_forall fun n => (H n).meas.aestronglyMeasurable.mul (((cd (hd n)).sub (cd hg)).mul
        hφi.1.restrict)) ?_ ((hφi.norm.const_mul _).const_mul _).restrict
      ((ae_restrict_iff' hBm).2 (.of_forall fun z hz => ?_))
    · filter_upwards [hm] with n hn
      refine (ae_restrict_iff' hBm).2 (.of_forall fun z hz => ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul ((H n).bd z) (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (add_le_add (hn z hz) (hgm z hz))) (norm_nonneg _)) (by positivity) hC
    · have h1 : Tendsto (fun n => C * (‖deriv (h n) z - deriv g z‖ * ‖φ z‖)) atTop (𝓝 0) := by
        have h2 := (((hld.tendsto_at hz).sub_const (deriv g z)).norm.mul_const ‖φ z‖).const_mul C
        simpa using h2
      refine squeeze_zero_norm (fun n => ?_) h1
      rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right ((H n).bd z) (by positivity)
  have r3 : Tendsto (fun n => ∫ z in B, ν n (h n z) * conj (deriv (h n) z) * φ z)
      atTop (𝓝 (∫ z in B, ω z * (deriv g z * φ z))) := by
    have h1 := r1.add r2
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hm] with n hn
    have k1 : IntegrableOn (fun z => ν n z * (deriv g z * φ z)) B := (hφi.restrict.bdd_mul (c :=
        m) (cd hg) ((ae_restrict_iff' hBm).2 (.of_forall hgm))).bdd_mul (c := C) (H
        n).meas.aestronglyMeasurable (.of_forall (H n).bd)
    have k2 : IntegrableOn (fun z => ν n z * ((deriv (h n) z - deriv g z) * φ z)) B :=
        (hφi.restrict.bdd_mul (c := m + m) ((cd (hd n)).sub (cd hg)) ((ae_restrict_iff' hBm).2
        (.of_forall fun z hz => (norm_sub_le _ _).trans (add_le_add (hn z hz) (hgm z
        hz))))).bdd_mul (c := C) (H n).meas.aestronglyMeasurable (.of_forall (H n).bd)
    rw [← integral_add k1 k2]
    refine setIntegral_congr_ae hBm ?_
    filter_upwards [hinv n] with z hz hzB
    rw [hz hzB]; ring
  have hfin := tendsto_nhds_unique l2 r3
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun z hz => by rw
      [image_eq_zero_of_notMem_tsupport fun h => hz (hψs h), zero_smul]]
  have e2 : ∀ z, ψ z • (ω (g z) * conj (deriv g z) - ω z * deriv g z) = ω (g z) * conj (deriv g z)
      * φ z - ω z * (deriv g z * φ z) := fun z => by rw [real_smul, hφ]; ring
  simp only [e2]
  rw [integral_sub, hfin, sub_self]
  · exact i1.mul_bdd (c := Cφ) hφi.1.restrict (.of_forall hCφ)
  · refine (i2.mul_bdd (c := Cφ) hφi.1.restrict (.of_forall hCφ)).congr (.of_forall fun z => by
      dsimp only; ring)

/-- **weak limits of invariant coefficients are invariant** -/
theorem weakLim : Ly.WeakLim :=
  by
  intro g h ν N C R hN hd hg hl hg0 hm hb hs hinv
  have H : ∀ n, Bm (ν n) C R := fun n => ⟨hm n, hb n, hs n⟩
  obtain ⟨φ, ω, hφ, H', hw⟩ := sel H
  refine ⟨φ, ω, hφ, H'.meas, H'.bd, H'.supp, ?_, cau (fun n => H (φ n)) H' hw⟩
  have hl' : TendstoLocallyUniformlyOn (fun n => h (φ n)) g atTop N := fun u hu x hx =>
    by
    obtain ⟨t, ht, h1⟩ := hl u hu x hx
    exact ⟨t, ht, hφ.tendsto_atTop.eventually h1⟩
  have hld : TendstoLocallyUniformlyOn (fun n => deriv (h (φ n))) (deriv g) atTop N :=
    hl'.deriv (.of_forall fun n => hd (φ n)) hN
  have key :
    volume {z | z ∈ N ∧ deriv g z ≠ 0 ∧ ¬ω (g z) * conj (deriv g z) = ω z * deriv g z} =
      0 :=
    by
    refine measure_null_of_locally_null _ fun z₀ ⟨hz, h0, _⟩ => ?_
    set c := deriv g z₀ with hc
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 h0
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ N ∧ ‖deriv g z - c‖ < ‖c‖ / 4 :=
      by
      refine (hN.eventually_mem hz).and ?_
      have h2 := ((hg.deriv hN).differentiableAt (hN.mem_nhds hz)).continuousAt
      have h3 := h2.eventually (ball_mem_nhds _ (show 0 < ‖c‖ / 4 by positivity))
      exact h3.mono fun z hz => mem_ball_iff_norm.1 hz
    obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
    have hBN : ball z₀ r ⊆ N := fun z hz => (h2 (ball_subset_closedBall hz)).1
    have h3 : ∀ᶠ n in atTop, ∀ z ∈ ball z₀ r, ‖deriv (h (φ n)) z - c‖ ≤ ‖c‖ / 2 :=
      by
      have h4 :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hN).1 hld (closedBall z₀ r)
          (fun z hz => (h2 hz).1) (isCompact_closedBall _ _)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h4 (‖c‖ / 4) (by positivity)] with n
        hn z hz
      have h5 := hn z (ball_subset_closedBall hz)
      have h6 := (h2 (ball_subset_closedBall hz)).2
      rw [dist_comm, dist_eq_norm] at h5
      rw [← sub_add_sub_cancel _ (deriv g z)]
      exact (norm_add_le _ _).trans (by linarith)
    have hg1 : ∀ z ∈ ball z₀ r, ‖deriv g z - c‖ ≤ ‖c‖ / 2 := fun z hz => by
      linarith [(h2 (ball_subset_closedBall hz)).2]
    have nb : ∀ x : ℂ, ‖x - c‖ ≤ ‖c‖ / 2 → ‖x‖ ≤ 2 * ‖c‖ := fun x hx => by
      linarith [norm_sub_norm_le x c]
    have h7 :=
      inv_loc (m := 2 * ‖c‖) isOpen_ball measure_ball_lt_top (fun n => H (φ n)) H' hw
        (fun n => (hd (φ n)).mono hBN) (hg.mono hBN) (hl'.mono hBN)
        (h3.mono fun n hn => inj_ball h0 ((hd (φ n)).mono hBN) hn)
        (inj_ball h0 (hg.mono hBN) hg1) (h3.mono fun n hn z hz => nb _ (hn z hz))
        (fun z hz => nb _ (hg1 z hz))
        (fun n => (hinv (φ n)).mono fun z hz hzB => hz (hBN hzB))
    refine ⟨ball z₀ r ∩ {z | ¬ω (g z) * conj (deriv g z) = ω z * deriv g z}, ?_, ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hr),
        self_mem_nhdsWithin] with z a1 a2 using ⟨a1, a2.2.2⟩
    · refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h7)
      exact fun h8 => hz.2 (sub_eq_zero.1 (h8 hz.1))
  have h1 :
    ∀ᵐ z, ¬(z ∈ N ∧ deriv g z ≠ 0 ∧ ¬ω (g z) * conj (deriv g z) = ω z * deriv g z) := by
    rw [ae_iff]; simpa only [not_not] using key
  filter_upwards [h1, hg0] with z a1 a2 hz
  by_contra h2; exact a1 ⟨hz, a2 hz, h2⟩

end MLC.Dh
