/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs
public import LeanPool.MandelbrotLocalConnectivity.StrB
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.Uniqueness

/-!
# Tools for the pull-back argument (`Tun.PullBack`), XVIII: quasiconformality from a local condition

* `wind_all`: a homeomorphism of the plane that preserves the orientation of one circle preserves
  the orientation of all circles;
* `geo_of`: **a homeomorphism of the plane that is metrically quasiconformal outside a finite set,
  and preserves the orientation of one circle, is quasiconformal**;
* `comp_unif`: the constant of a composition depends only on the constants of the maps. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real unitInterval

noncomputable section
namespace MLC.Pb
open MLC.Gehr MLC.Str MLC.BersR MLC.Mr NoWanderingDomains

/-- **the orientation is the same on all circles** -/
theorem wind_all (h : ℂ ≃ₜ ℂ) {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : PlanarPairs.WindAt h z₀ r₀) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    PlanarPairs.WindAt h z r :=
  by
  let P : I → ℂ := fun s => (1 - (s : ℝ) : ℂ) * z₀ + (s : ℝ) * z
  let Q : I → ℝ := fun s => (1 - (s : ℝ)) * r₀ + (s : ℝ) * r
  have hQ : ∀ s, 0 < Q s := fun s => by
    have h1 := s.property.1; have h2 := s.property.2
    rcases eq_or_lt_of_le h1 with h3 | h3
    · simp only [Q, ← h3]; linarith
    · have := mul_pos h3 hr
      have := mul_nonneg (sub_nonneg.2 h2) hr₀.le
      simp only [Q]; linarith
  let Γ : C(I × Circle, ℂ) := ⟨fun x => h (P x.1 + Q x.1 * (x.2 : ℂ)) - h (P x.1), by
    have := h.continuous;
      simp only [P, Q]; fun_prop⟩
  have hne : ∀ s u, Γ.curry s u ≠ 0 := fun s u e =>
    by
    have h1 : h (P s + Q s * (u : ℂ)) = h (P s) := sub_eq_zero.1 e
    have h2 : (Q s : ℂ) * (u : ℂ) = 0 := by linear_combination h.injective h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact (hQ s).ne' (ofReal_eq_zero.1 h3)
    · exact Circle.coe_ne_zero _ h3
  have iff : ∀ s, PlanarPairs.Wind (Γ.curry s) ↔ PlanarPairs.WindAt h (P s) (Q s) :=
    fun s => by
    unfold PlanarPairs.Wind PlanarPairs.WindAt
    have :
      ∀ t : ℝ, Γ.curry s (Circle.exp t) = h (P s + Q s * exp (t * Complex.I)) - h (P s) :=
      fun t => by simp [Γ, Circle.coe_exp]
    simp only [this]
  have h1 :=
    (iff 1).1
      (PlanarPairs.wind_family Γ.curry.continuous hne ((iff 0).2 (by simpa [P, Q] using h0))
        1)
  simpa [P, Q] using h1

/-- the Jacobian is not negative -/
lemma det_nonneg (h : ℂ ≃ₜ ℂ) {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : PlanarPairs.WindAt h z₀ r₀) (z : ℂ) : 0 ≤ (fderiv ℝ h z).det :=
  by
  by_cases hd : DifferentiableAt ℝ h z
  · by_cases h1 : (fderiv ℝ h z).det = 0
    · exact h1.ge
    · refine ((windingOne_iff_det_pos h.continuous hd h1).1 ?_).le
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨L, l1, l2, l3⟩ := wind_all h hr₀ h0 z hr
      exact ⟨L, l1, fun θ => (l2 θ).symm, by rw [l3]; ring⟩
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp [ContinuousLinearMap.det]

variable {N M : Set ℂ} {h s : ℂ → ℂ} {H L : ℝ}

/-- **factorization**, for a map whose Jacobian is not negative -/
theorem factor_nn (hh : MQc N h H) (hd : ∀ z, 0 ≤ (fderiv ℝ h z).det) :
    ∃ (b : BeltramiCoeff) (D : ℂ ≃ₜ ℂ),
      IsQCAnalytic D b ∧ DifferentiableOn ℂ (fun w => h (D.symm w)) (D '' N) :=
  by
  classical
  have hκ : 1 ≤ max H 1 := le_max_right _ _
  set k := (max H 1 - 1) / (max H 1 + 1) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := by rw [hk, div_lt_one (by linarith)]; linarith
  have key :
    ∀ᵐ z,
      z ∈ N → (dz h z = 0 ∧ dzbar h z = 0) ∨ (dz h z ≠ 0 ∧ ‖dzbar h z‖ ≤ k * ‖dz h z‖) :=
    by
    filter_upwards [hh.ae_diff] with z h1 hz
    have h3 := sq_norm_le_det hh hz (h1 hz)
    rcases eq_or_lt_of_le (hd z) with h2 | h2
    · rw [← h2, abs_zero, mul_zero] at h3
      have h4 : fderiv ℝ h z = 0 :=
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
      left; simp [dz, dzbar, h4]
    · right
      refine ⟨dz_ne_zero h2, norm_dzbar_le hκ h2 ?_⟩
      rw [abs_of_pos h2] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)
  obtain ⟨b, hb, -⟩ :=
    exists_beltrami (μ := N.indicator fun z => dzbar h z / dz h z)
      ((coeff_meas h).indicator hh.isOpen.measurableSet) hk0 hk1
      (by
        filter_upwards [key] with z h1
        by_cases hz : z ∈ N
        · rw [indicator_of_mem hz]
          rcases h1 hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3, div_zero, norm_zero]; exact hk0
          · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h2)]; exact h3
        · rw [indicator_of_notMem hz, norm_zero]; exact hk0)
  obtain ⟨f, hf⟩ := mrmt_exists b
  refine ⟨b, hf.1.1.homeomorph f, hf, hol_quot (D := hf.1.1.homeomorph f) hf hh ?_⟩
  filter_upwards [key] with z h1 hz
  rw [hb, indicator_of_mem hz]
  rcases h1 hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3, mul_zero]
  · rw [div_mul_cancel₀ _ h2]

/-- **Quasiconformality from the local condition.** -/
theorem geo_of (h : ℂ ≃ₜ ℂ) {E : Set ℂ} (hE : E.Finite) (hh : MQc Eᶜ h H) {z₀ : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : PlanarPairs.WindAt h z₀ r₀) : ∃ K, IsQCGeometric h K :=
  by
  obtain ⟨b, D, hD, h1⟩ := factor_nn hh (det_nonneg h hr₀ h0)
  have h2 : Differentiable ℂ fun w => h (D.symm w) := fun w =>
    by
    have h3 :=
      hasFPowerSeriesOnBall_of_differentiable_off_countable (R := 1) (c := w) (f := fun w =>
        h (D.symm w)) (s := D '' E) (hE.image D).countable
        (h.continuous.comp D.symm.continuous).continuousOn
        (fun z hz => by
          have h4 : IsOpen (D '' Eᶜ) := D.isOpenMap _ hh.isOpen
          refine
            h1.differentiableAt
              (h4.mem_nhds
                ⟨D.symm z, fun h => hz.2 ⟨_, h, D.apply_symm_apply z⟩,
                  D.apply_symm_apply z⟩))
        one_pos
    exact h3.analyticAt.differentiableAt
  obtain ⟨a, d, ha, hd⟩ :=
    eq_affine_of_differentiable_of_injective h2 (h.injective.comp D.symm.injective)
  refine ⟨b.K, ?_⟩
  have h3 := isQCGeometric_affine_comp (d := d) (geometric hD) ha
  have h4 : (affineMap a d ∘ D : ℂ → ℂ) = h :=
    by
    funext z
    have := congrFun hd (D z)
    simp only [D.symm_apply_apply] at this
    rw [this]; rfl
  rwa [h4] at h3

/-- **the constant of a composition** -/
theorem comp_unif (H L : ℝ) :
    ∃ S : ℝ,
      ∀ (N M : Set ℂ) (h s : ℂ → ℂ),
        MQc N h H → MQc M s L → MapsTo s M N → MQc M (fun z => h (s z)) S :=
  by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨S, -, key⟩ := large H n
  refine
    ⟨S, fun N M h s hh hs hm =>
      ⟨hs.isOpen, hh.cont.comp hs.cont hm, fun a ha b hb e =>
        hs.inj ha hb (hh.inj (hm ha) (hm hb) e), fun z hz => ?_⟩⟩
  obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (key N h hh (s z) (hm hz))
  obtain ⟨ε, hε, h2⟩ :=
    Metric.eventually_nhds_iff.1
      (((hs.cont.continuousAt (hs.isOpen.mem_nhds hz)).eventually (ball_mem_nhds _ hδ)).and
        (hs.isOpen.mem_nhds hz))
  filter_upwards [hs.met z hz, Ioo_mem_nhdsGT hε] with r hr hrε a b ha hb
  obtain ⟨b1, b2⟩ := h2 (y := b) (by rw [hb]; exact hrε.2)
  have hbz : b ≠ z := dist_pos.1 (by rw [hb]; exact hrε.1)
  have h3 : 0 < dist (s b) (s z) := dist_pos.2 fun e => hbz (hs.inj b2 hz e)
  exact h1 ⟨h3, b1⟩ _ _ ((hr a b ha hb).trans (by gcongr)) rfl

end MLC.Pb
