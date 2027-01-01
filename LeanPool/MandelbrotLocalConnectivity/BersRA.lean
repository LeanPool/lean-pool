/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SlodD
public import LeanPool.MandelbrotLocalConnectivity.GehrB
public import LeanPool.MandelbrotLocalConnectivity.PropositionA3

/-! # The Bers-Royden theorem

Let `m` be a holomorphic motion of the plane over the unit disk (`IsMot univ m`) by surjective
maps. Then for almost every `z ∈ ℂ` -- one null set for all times -- there are holomorphic
functions `α`, `β` on the unit disk with `α(0) = 1`, `β(0) = 0`, such that **for every** `s` in
the disk `m s` is differentiable at `z` with
`D(m s)(z) h = α(s) h + β(s) hBar`, `α(s) ≠ 0` and `|β(s)| ≤ |s| |α(s)|` (`bers_royden`). In
particular the derivative is nondegenerate and the dilatation of `m s` is at most
`(1 + |s|) / (1 - |s|)`.

Sketch: by Schottky's theorem each `m s` is metrically quasiconformal, with a constant that is
locally uniform in `s`. The image areas, integrated over `s`, form one locally finite measure on
the
`z`-plane; its density bounds the difference quotients `(m s (z + h) - m s z) / h` for almost
every `z`, locally uniformly in `s` (`star`). These quotients are zero-free and holomorphic in
`s`,
and equal to `1` at `s = 0`; so by the theorems of Montel and Hurwitz their limits are zero-free.
This gives `|β| < |α|`, and Schwarz's lemma gives `|β/α| ≤ |s|`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.BersR
open MLC.Near (Schottky)
open MLC.Slod MLC.Gehr

variable {m n : ℂ → ℂ → ℂ}

/-! ## 1. The maps of a motion are metrically quasiconformal -/

/--
the metric condition holds at all scales, uniformly over all motions of the plane and `|s| ≤ ρ`
-/
lemma cond_uniform (hS : Schottky) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ H : ℝ,
      1 ≤ H ∧
        ∀ m : ℂ → ℂ → ℂ,
          IsMot univ m → ∀ s : ℂ, ‖s‖ ≤ ρ → ∀ z r, 0 < r → Cond (m s) H z r :=
  by
  obtain ⟨S, hS1, h⟩ := IsMot.qs hS 1 hρ
  refine ⟨S, hS1, fun m hm s hs z r hr a b ha hb => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact
    h univ m hm a trivial b trivial z trivial
      (fun e => by rw [e, dist_self] at hb; exact hr.ne hb)
      (by rw [← dist_eq_norm, ← dist_eq_norm, ha, hb, one_mul]) s hs

lemma slice {F : ℂ → ℂ → ℂ}
    (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball 0 1 ×ˢ univ)) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) : Continuous (F s) :=
  by
  rw [← continuousOn_univ]
  exact hF.comp (f := fun z : ℂ => (s, z)) (by fun_prop) fun z _ => ⟨hs, trivial⟩

/-- **each map of a motion of the plane is metrically quasiconformal** -/
theorem mqc (hS : Schottky) (h : IsMot univ m) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    ∃ H, MQc univ (m s) H :=
  by
  obtain ⟨H, -, h1⟩ := cond_uniform hS (mem_ball_zero_iff.1 hs)
  exact
    ⟨H, isOpen_univ, (slice (h.continuousOn hS) hs).continuousOn, h.inj s hs, fun z _ => by
      filter_upwards [self_mem_nhdsWithin] with r hr using h1 m h s le_rfl z r hr⟩

/-! ## 2. The difference quotients are bounded at almost every point -/

/-- the image areas, integrated over the times `|s| ≤ R` -/
noncomputable def nuT (n : ℂ → ℂ → ℂ) (R : ℝ) : Measure ℂ :=
  (volume.restrict (closedBall (0 : ℂ) R ×ˢ (univ : Set ℂ))).map fun p : ℂ × ℂ => n p.1 p.2

section
variable (hci : ContinuousOn (fun p : ℂ × ℂ => n p.1 p.2) (ball 0 1 ×ˢ univ))
  (hmn : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, n s (m s z) = z)
  (hnm : ∀ s ∈ ball (0 : ℂ) 1, ∀ w, m s (n s w) = w)
include hci

lemma nuT_apply {R : ℝ} (hR : R < 1) {E : Set ℂ} (hE : MeasurableSet E) :
    nuT n R E =
      volume
        ((fun p : ℂ × ℂ => n p.1 p.2) ⁻¹' E ∩ closedBall (0 : ℂ) R ×ˢ (univ : Set ℂ)) :=
  by
  have hm : MeasurableSet (closedBall (0 : ℂ) R ×ˢ (univ : Set ℂ)) :=
    measurableSet_closedBall.prod MeasurableSet.univ
  rw [nuT,
    Measure.map_apply_of_aemeasurable
      ((hci.mono (prod_mono (closedBall_subset_ball hR) subset_rfl)).aemeasurable hm) hE,
    Measure.restrict_apply' hm]

include hmn in
lemma nuT_ge {R : ℝ} (hR : R < 1) {E : Set ℂ} (hE : MeasurableSet E) :
    ∫⁻ s in ball (0 : ℂ) R, volume (m s '' E) ≤ nuT n R E :=
  by
  rw [nuT_apply hci hR hE, ← measure_toMeasurable]
  set T :=
    toMeasurable volume
      ((fun p : ℂ × ℂ => n p.1 p.2) ⁻¹' E ∩ closedBall (0 : ℂ) R ×ˢ (univ : Set ℂ))
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  rw [Measure.volume_eq_prod, Measure.prod_apply hT]
  refine
    (setLIntegral_mono' measurableSet_ball fun s hs => measure_mono ?_).trans
      (setLIntegral_le_lintegral _ _)
  rintro _ ⟨z, hz, rfl⟩
  refine subset_toMeasurable _ _ ⟨?_, ball_subset_closedBall hs, trivial⟩
  rw [mem_preimage, hmn s (ball_subset_ball hR.le hs)]; exact hz

include hnm in
lemma nuT_finite (hc : ContinuousOn (fun p : ℂ × ℂ => m p.1 p.2) (ball 0 1 ×ˢ univ)) {R : ℝ}
    (hR : R < 1) : IsLocallyFiniteMeasure (nuT n R) :=
  by
  refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ closedBall x 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn
      (hc.mono (prod_mono (closedBall_subset_ball hR) (subset_univ _)))
  rw [nuT_apply hci hR measurableSet_ball]
  refine
    (measure_mono (t := closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) C) ?_).trans_lt
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top
  rintro ⟨s, w⟩ ⟨h1, h2, -⟩
  refine ⟨h2, ?_⟩
  have h3 := hC (s, n s w) ⟨h2, ball_subset_closedBall h1⟩
  rw [mem_closedBall_zero_iff]
  simpa only [hnm s (closedBall_subset_ball hR h2)] using h3

end

/-- the sub-mean value property of `|q|²` -/
lemma sq_mean {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1)) {r R : ℝ} (hrR : r < R)
    (hR : R < 1) {s : ℂ} (hs : ‖s‖ ≤ r) :
    π * (R - r) ^ 2 * ‖q s‖ ^ 2 ≤ ∫ w in ball (0 : ℂ) R, ‖q w‖ ^ 2 := by
  have h0 : ball s (1 - r) ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have h1 := Ident.area_mean (g := fun w => q w ^ 2) (x := s) (r := R - r) (R := 1 - r)
      (by linarith) (by linarith) ((hq.mono h0).fun_pow 2)
  have h2 : IntegrableOn (fun w => ‖q w‖ ^ 2) (ball (0 : ℂ) R) :=
    ((((hq.continuousOn.mono (closedBall_subset_ball hR)).norm).pow 2).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h3 : ball s (R - r) ⊆ ball 0 R := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  calc π * (R - r) ^ 2 * ‖q s‖ ^ 2 = ‖∫ w in ball s (R - r), q w ^ 2‖ := by
        rw [h1, norm_mul, norm_real, norm_pow, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∫ w in ball s (R - r), ‖q w ^ 2‖ := norm_integral_le_integral_norm _
    _ = ∫ w in ball s (R - r), ‖q w‖ ^ 2 := by simp only [norm_pow]
    _ ≤ _ := setIntegral_mono_set h2 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ h3)

lemma star (hS : Schottky) (h : IsMot univ m) (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective
    (m s)) {r R : ℝ} (hrR : r < R) (hR : R < 1) :
    ∀ᵐ z : ℂ, ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ v : ℂ, ‖v‖ = ρ → ∀ s : ℂ, ‖s‖ ≤ r → ‖m s (z + v)
        - m s z‖ ≤ C * ‖v‖ := by
  choose! n hn using hsurj
  have hmn : ∀ s ∈ ball (0 : ℂ) 1, ∀ z, n s (m s z) = z := fun s hs z => h.inj s hs trivial
      trivial (hn s hs _)
  have hc := h.continuousOn hS
  have hci := h.continuousOn_inv hS hn
  have := nuT_finite hci hn hc hR
  obtain ⟨H, hH1, hH⟩ := cond_uniform hS hR
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (nuT n R) volume, (nuT n R).rnDeriv_lt_top
      volume] with z h1 h2
  set L := (nuT n R).rnDeriv volume z + 1
  have hL : L ≠ ∞ := ENNReal.add_ne_top.2 ⟨h2.ne, ENNReal.one_ne_top⟩
  have hd : 0 < R - r := sub_pos.2 hrR
  have hpi := Real.pi_pos
  refine ⟨√(H ^ 2 * L.toReal / (π * (R - r) ^ 2)), ?_⟩
  filter_upwards [h1.eventually_lt_const (ENNReal.lt_add_right h2.ne one_ne_zero),
      self_mem_nhdsWithin] with ρ k1 hρ v hv s hs
  have hρ0 : 0 < ρ := hρ
  set q : ℂ → ℂ := fun s => m s (z + v) - m s z
  have hq : DifferentiableOn ℂ q (ball 0 1) := (h.hol _ trivial).sub (h.hol _ trivial)
  have k2 : nuT n R (closedBall z ρ) ≤ ENNReal.ofReal (L.toReal * (ρ ^ 2 * π)) := by
    have hvol : volume (closedBall z ρ) = ENNReal.ofReal (ρ ^ 2 * π) := by
      rw [Complex.volume_closedBall, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow
          hρ0.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have hv0 : volume (closedBall z ρ) ≠ 0 := by rw [hvol]; exact (ENNReal.ofReal_pos.2 (by
        positivity)).ne'
    rw [ENNReal.div_lt_iff (Or.inl hv0) (Or.inl measure_closedBall_lt_top.ne), hvol] at k1
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL]; exact k1.le
  have k3 : ∀ s ∈ ball (0 : ℂ) R, ENNReal.ofReal (‖q s‖ ^ 2) ≤ ENNReal.ofReal (H ^ 2 / π)
      * volume (m s '' closedBall z ρ) := fun s hs => by
    have hs1 : s ∈ ball (0 : ℂ) 1 := ball_subset_ball hR.le hs
    have hcs := slice hc hs1
    have k4 := inner hcs.continuousOn (h.inj s hs1) (isCompact_closedBall z ρ) (subset_univ _)
        hρ0 subset_rfl (hH m h s (mem_ball_zero_iff.1 hs).le z ρ hρ0) (a := z + v)
      (by rw [dist_eq_norm, add_sub_cancel_left, hv])
    have k5 := nu_apply (isCompact_closedBall z ρ) hcs.continuousOn ((h.inj s hs1).mono
        (subset_univ (closedBall z ρ))) (E := closedBall z ρ) isClosed_closedBall.measurableSet
    rw [inter_self] at k5
    have k6 : volume (m s '' closedBall z ρ) ≠ ∞ := ((isCompact_closedBall z ρ).image
        hcs).measure_lt_top.ne
    rw [Measure.real, k5, dist_eq_norm] at k4
    rw [← ENNReal.ofReal_toReal k6, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi, mul_comm]; exact k4
  have k7 : ∫ w in ball (0 : ℂ) R, ‖q w‖ ^ 2 ≤ H ^ 2 * L.toReal * ρ ^ 2 := by
    have h2 : IntegrableOn (fun w => ‖q w‖ ^ 2) (ball (0 : ℂ) R) :=
      ((((hq.continuousOn.mono (closedBall_subset_ball hR)).norm).pow 2).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal h2
        (ae_of_all _ fun _ => sq_nonneg _)]
    calc _ ≤ ∫⁻ s in ball (0 : ℂ) R, ENNReal.ofReal (H ^ 2 / π) * volume (m s '' closedBall z ρ)
        := setLIntegral_mono' measurableSet_ball k3
      _ = ENNReal.ofReal (H ^ 2 / π) * ∫⁻ s in ball (0 : ℂ) R, volume (m s '' closedBall z ρ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (H ^ 2 / π) * ENNReal.ofReal (L.toReal * (ρ ^ 2 * π)) :=
          by gcongr; exact (nuT_ge hci hmn hR isClosed_closedBall.measurableSet).trans k2
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have k8 := (sq_mean hq hrR hR hs).trans k7
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), hv, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      mul_comm]
  exact k8

/-- the difference quotient, as a function of the time -/
noncomputable def Q (m : ℂ → ℂ → ℂ) (z v s : ℂ) : ℂ := (m s (z + v) - m s z) / v

/-- the family of the difference quotients at `z` is locally bounded -/
def LocBdd (m : ℂ → ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x ∈ ball (0 : ℂ) 1,
    ∃ r > 0,
      ball x r ⊆ ball 0 1 ∧ ∃ B : ℝ, ∀ᶠ v in 𝓝[≠] (0 : ℂ), ∀ w ∈ ball x r, ‖Q m z v w‖ ≤ B

/--
**one null set**: for almost every `z` the difference quotients are bounded, locally uniformly in
the time
-/
theorem locBdd (hS : Schottky) (h : IsMot univ m)
    (hsurj : ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (m s)) : ∀ᵐ z : ℂ, LocBdd m z :=
  by
  have h1 :=
    ae_all_iff.2 fun k : ℕ =>
      star hS h hsurj (r := 1 - 1 / ((k : ℝ) + 1)) (R := 1 - 1 / ((k : ℝ) + 2))
        (sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _)
        (by
          have : 0 < 1 / ((k : ℝ) + 2) := by positivity
          linarith)
  filter_upwards [h1] with z hz x hx
  obtain ⟨ρ, hρ1, hρ⟩ := ball_nhds_le hx
  obtain ⟨r, hr, hρ⟩ := Metric.eventually_nhds_iff_ball.1 hρ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hρ1)
  obtain ⟨C, hC⟩ := hz k
  refine ⟨r, hr, fun w hw => mem_ball_zero_iff.2 ((hρ w hw).trans_lt hρ1), C, ?_⟩
  have h2 : Tendsto (fun v : ℂ => ‖v‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  filter_upwards [h2.eventually hC, self_mem_nhdsWithin] with v hv hv0 w hw
  rw [Q, norm_div, div_le_iff₀ (norm_pos_iff.2 hv0)]
  exact hv v rfl w ((hρ w hw).trans (by linarith))

/-! ## 3. The derivative as a function of the time -/

/-- the real linear map `h ↦ a h + b hBar` -/
noncomputable def wir (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma wir_apply (a b v : ℂ) : wir a b v = a * v + b * conj v := by simp [wir]

lemma wir_of (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = (L 1 + L I / I) / 2 * v + (L 1 - L I / I) / 2 * conj v :=
  by
  have h1 : L v = v.re * L 1 + v.im * L I :=
    by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have h2 : v = v.re + v.im * I := (re_add_im v).symm
  have h3 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  rw [h3, h1]; nth_rw 3 [h2]
  field_simp; ring

variable {z : ℂ}

lemma Q_hol (h : IsMot univ m) (v : ℂ) : DifferentiableOn ℂ (Q m z v) (ball 0 1) :=
  ((h.hol _ trivial).sub (h.hol _ trivial)).div_const _

lemma Q_zero (h : IsMot univ m) {v : ℂ} (hv : v ≠ 0) : Q m z v 0 = 1 := by
  rw [Q, h.start _ trivial, h.start _ trivial, add_sub_cancel_left, div_self hv]

lemma Q_ne (h : IsMot univ m) {v : ℂ} (hv : v ≠ 0) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    Q m z v s ≠ 0 :=
  div_ne_zero (h.sub_ne trivial trivial (by simpa using hv) hs) hv

lemma Q_diff {s : ℂ} (hd : DifferentiableAt ℝ (m s) z) :
    Tendsto (fun v => Q m z v s - fderiv ℝ (m s) z v / v) (𝓝[≠] 0) (𝓝 0) :=
  by
  have h1 :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd.hasFDerivAt).tendsto_div_nhds_zero.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  refine h1.congr fun v => ?_
  rw [Q, sub_div (_ - _)]

/-- Montel for a family of difference quotients -/
lemma montelQ (h : IsMot univ m) (hb : LocBdd m z) {ι : Type*} (𝒰 : Ultrafilter ι)
    {v : ι → ℂ} (hv : Tendsto v 𝒰 (𝓝[≠] 0)) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧
        TendstoLocallyUniformlyOn (fun i => Q m z (v i)) g 𝒰 (ball 0 1) :=
  Ident.montel isOpen_ball fun x hx =>
    by
    obtain ⟨r, hr, hsub, B, hB⟩ := hb x hx
    exact ⟨r, hr, B, (hv.eventually hB).mono fun i hi => ⟨(Q_hol h _).mono hsub, hi⟩⟩

lemma dir_tendsto {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0) {e : ℂ} (he : e ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * e) 𝒰 (𝓝[≠] 0) :=
  by
  refine Tendsto.mono_left (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) h𝒰
  · have h1 : Continuous fun t : ℝ => (t : ℂ) * e := by fun_prop
    have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ht)) he

/--
**The derivative of `m s` at a good point `z` depends holomorphically on `s`**, and exists for all
`s` in the disk.
-/
theorem deriv_hol (h : IsMot univ m) (hb : LocBdd m z) {D : Set ℂ} (hD1 : D ⊆ ball 0 1)
    (hD : ball (0 : ℂ) 1 ⊆ closure D) (hd : ∀ s ∈ D, DifferentiableAt ℝ (m s) z) :
    ∃ α β : ℂ → ℂ,
      DifferentiableOn ℂ α (ball 0 1) ∧
        DifferentiableOn ℂ β (ball 0 1) ∧
          α 0 = 1 ∧
            β 0 = 0 ∧
              ∀ s ∈ ball (0 : ℂ) 1,
                Tendsto (fun v => Q m z v s - (α s + β s * (conj v / v))) (𝓝[≠] 0) (𝓝 0) :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hq :
    ∀ e : ℂ,
      e ≠ 0 →
        ∃ q : ℂ → ℂ,
          DifferentiableOn ℂ q (ball 0 1) ∧
            q 0 = 1 ∧ ∀ s ∈ D, q s = fderiv ℝ (m s) z e / e :=
    fun e he => by
    have hv := dir_tendsto h𝒰 he
    obtain ⟨q, k1, k2⟩ := montelQ h hb 𝒰 hv
    refine
      ⟨q, k1, tendsto_nhds_unique (k2.tendsto_at h0) (tendsto_const_nhds.congr' ?_),
        fun s hs => ?_⟩
    · filter_upwards [hv.eventually self_mem_nhdsWithin] with t ht using (Q_zero h ht).symm
    · have k3 := (k2.tendsto_at (hD1 hs)).sub ((Q_diff (hd s hs)).comp hv)
      rw [sub_zero] at k3
      refine tendsto_nhds_unique k3 (tendsto_const_nhds.congr' ?_)
      filter_upwards [h𝒰 self_mem_nhdsWithin] with t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      simp only [Function.comp]
      rw [sub_sub_cancel, ← real_smul, map_smul, real_smul, real_smul,
        mul_div_mul_left _ _ ht0]
  obtain ⟨q₁, a1, a2, a3⟩ := hq 1 one_ne_zero
  obtain ⟨q₂, b1, b2, b3⟩ := hq I I_ne_zero
  have hα : DifferentiableOn ℂ (fun s => (q₁ s + q₂ s) / 2) (ball 0 1) :=
    (a1.add b1).div_const _
  have hβ : DifferentiableOn ℂ (fun s => (q₁ s - q₂ s) / 2) (ball 0 1) :=
    (a1.sub b1).div_const _
  refine ⟨_, _, hα, hβ, by rw [a2, b2]; norm_num, by rw [a2, b2]; norm_num, fun s hs => ?_⟩
  set α := fun s => (q₁ s + q₂ s) / 2
  set β := fun s => (q₁ s - q₂ s) / 2
  rw [tendsto_iff_ultrafilter]
  intro 𝒱 h𝒱
  have hu : ∀ v : ℂ, ‖conj v / v‖ ≤ 1 := fun v => by
    rw [norm_div, RCLike.norm_conj]
    exact div_self_le_one _
  obtain ⟨g, g1, g2⟩ :=
    Ident.montel (𝒰 := 𝒱) (F := fun v s => Q m z v s - (α s + β s * (conj v / v)))
      isOpen_ball fun x hx =>
      by
      obtain ⟨r, hr, hsub, B, hB⟩ := hb x hx
      have c1 :=
        ((hα.differentiableAt
                (isOpen_ball.mem_nhds hx)).continuousAt.norm).eventually_le_const
          (lt_add_one _)
      have c2 :=
        ((hβ.differentiableAt
                (isOpen_ball.mem_nhds hx)).continuousAt.norm).eventually_le_const
          (lt_add_one _)
      obtain ⟨r', hr', c3⟩ := Metric.eventually_nhds_iff_ball.1 (c1.and c2)
      refine
        ⟨min r r', lt_min hr hr', B + ((‖α x‖ + 1) + (‖β x‖ + 1) * 1),
          (hB.filter_mono h𝒱).mono fun v hv => ⟨?_, fun w hw => ?_⟩⟩
      · exact
          ((Q_hol h v).sub (hα.add (hβ.mul_const _))).mono
            ((ball_subset_ball (min_le_left _ _)).trans hsub)
      · have d1 := hv w (ball_subset_ball (min_le_left _ _) hw)
        obtain ⟨d2, d3⟩ := c3 w (ball_subset_ball (min_le_right _ _) hw)
        refine
          (norm_sub_le _ _).trans
            (add_le_add d1 ((norm_add_le _ _).trans (add_le_add d2 ?_)))
        rw [norm_mul]; exact mul_le_mul d3 (hu v) (norm_nonneg _) (by positivity)
  have hg0 : ∀ s ∈ D, g s = 0 := fun s hs =>
    by
    refine
      tendsto_nhds_unique (g2.tendsto_at (hD1 hs))
        (((Q_diff (hd s hs)).mono_left h𝒱).congr' ?_)
    filter_upwards [h𝒱 self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := hv
    rw [wir_of (fderiv ℝ (m s) z) v]
    simp only [α, β, a3 s hs, b3 s hs, div_one]
    field_simp
  have hg : g s = 0 :=
    (show EqOn g (fun _ => 0) D from hg0).of_subset_closure g1.continuousOn
      continuousOn_const hD1 hD hs
  have := g2.tendsto_at hs
  rwa [hg] at this

/-- a unit vector `e` with `ē / e = ω` -/
lemma exists_dir {ω : ℂ} (hω : ‖ω‖ = 1) : ∃ e : ℂ, e ≠ 0 ∧ conj e / e = ω := by
  refine ⟨exp (-(arg ω / 2 : ℝ) * I), exp_ne_zero _, ?_⟩
  rw [← exp_conj, ← exp_sub]
  have h1 := norm_mul_exp_arg_mul_I ω
  rw [hω, ofReal_one, one_mul] at h1
  conv_rhs => rw [← h1]
  congr 1
  simp only [map_mul, map_neg, conj_ofReal, conj_I]
  push_cast; ring

/-- **Bers and Royden.** For almost every `z`, with one null set for all times: every map `m s` of
the motion is differentiable at `z`, its derivative is `v ↦ α(s) v + β(s) vBar` with
`α`, `β` holomorphic in `s`, it is nondegenerate, and the complex dilatation `β(s) / α(s)` is at
most `|s|` in absolute value. -/
theorem bers_royden (hS : Schottky) (h : IsMot univ m) (hsurj : ∀ s ∈ ball (0 : ℂ) 1,
    Function.Surjective (m s)) :
    ∀ᵐ z : ℂ, ∃ α β : ℂ → ℂ, DifferentiableOn ℂ α (ball 0 1) ∧ DifferentiableOn ℂ β (ball 0 1)
        ∧ α 0 = 1 ∧ β 0 = 0 ∧
      ∀ s ∈ ball (0 : ℂ) 1, α s ≠ 0 ∧ ‖β s‖ ≤ ‖s‖ * ‖α s‖ ∧ HasFDerivAt (m s) (wir (α s) (β s))
          z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hdiff : ∀ᵐ z : ℂ, ∀ s ∈ D, s ∈ ball (0 : ℂ) 1 → DifferentiableAt ℝ (m s) z :=
      (ae_ball_iff hDc).2 fun s _ => by
    by_cases hs : s ∈ ball (0 : ℂ) 1
    · obtain ⟨H, hH⟩ := mqc hS h hs
      exact hH.ae_diff.mono fun z hz _ => hz trivial
    · exact Eventually.of_forall fun z hz => absurd hz hs
  filter_upwards [locBdd hS h hsurj, hdiff] with z hb hd
  obtain ⟨α, β, hα, hβ, hα0, hβ0, hlim⟩ := deriv_hol h hb (D := ball 0 1 ∩ D) inter_subset_left
      (hDd.open_subset_closure_inter isOpen_ball) fun s hs => hd s hs.2 hs.1
  refine ⟨α, β, hα, hβ, hα0, hβ0, ?_⟩
  -- no zeros, by Hurwitz
  have hne : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ s ∈ ball (0 : ℂ) 1, α s + β s * ω ≠ 0 := fun ω hω => by
    obtain ⟨e, he, hω'⟩ := exists_dir hω
    let 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
    have h𝒰 : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
    have hv := dir_tendsto h𝒰 he
    obtain ⟨q, k1, k2⟩ := montelQ h hb 𝒰 hv
    have k3 : ∀ s ∈ ball (0 : ℂ) 1, q s = α s + β s * ω := fun s hs => by
      have k4 := (k2.tendsto_at hs).sub ((hlim s hs).comp hv)
      rw [sub_zero] at k4
      refine tendsto_nhds_unique k4 (tendsto_const_nhds.congr' ?_)
      filter_upwards [h𝒰 self_mem_nhdsWithin] with t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      simp only [Function.comp]
      rw [sub_sub_cancel, map_mul, conj_ofReal, mul_div_mul_left _ _ ht0, hω']
    rcases Ident.hurwitz isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected k2 k1 fun x hx => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
      exact ⟨r, hr, (hv.eventually self_mem_nhdsWithin).mono fun t ht => ⟨(Q_hol h _).mono hsub,
          fun w hw => Q_ne h ht (hsub hw)⟩⟩ with k4 | k4
    · exact fun s hs => by rw [← k3 s hs]; exact k4 s hs
    · have := k4 0 h0
      rw [k3 0 h0, hα0, hβ0, zero_mul, add_zero] at this
      exact absurd this one_ne_zero
  -- hence `|β| < |α|`
  have hlt : ∀ s ∈ ball (0 : ℂ) 1, ‖β s‖ < ‖α s‖ := fun s hs => by
    have k1 : ∀ s ∈ ball (0 : ℂ) 1, ‖α s‖ - ‖β s‖ ≠ 0 := fun s hs e => by
      rw [sub_eq_zero] at e
      by_cases hb0 : β s = 0
      · rw [hb0, norm_zero, norm_eq_zero] at e
        exact hne 1 norm_one s hs (by rw [e, hb0]; ring)
      · refine hne (-α s / β s) (by rw [norm_div, norm_neg, e, div_self (norm_ne_zero_iff.2 hb0)])
          s hs ?_
        rw [mul_div_cancel₀ _ hb0]; ring
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨w, hw, k2⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hs h0
        (hα.continuousOn.norm.sub hβ.continuousOn.norm)
      (show (0 : ℝ) ∈ Icc (‖α s‖ - ‖β s‖) (‖α 0‖ - ‖β 0‖) from ⟨by linarith,
          by rw [hα0, hβ0]; simp⟩)
    exact k1 w hw k2
  have hα1 : ∀ s ∈ ball (0 : ℂ) 1, α s ≠ 0 := fun s hs e => by
    have := hlt s hs
    rw [e, norm_zero] at this; exact absurd this (not_lt.2 (norm_nonneg _))
  intro s hs
  refine ⟨hα1 s hs, ?_, ?_⟩
  · -- Schwarz
    have k1 := norm_le_norm_of_mapsTo_ball (f := fun s => β s / α s) (hβ.fun_div hα hα1)
        (fun w hw => by
      rw [mem_closedBall_zero_iff, norm_div]; exact div_le_one_of_le₀ (hlt w hw).le (norm_nonneg
          _)) (by simp [hβ0]) (mem_ball_zero_iff.1 hs)
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (hα1 s hs))] at k1
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have k1 := eventually_nhdsWithin_iff.1 ((Metric.tendsto_nhds.1 (hlim s hs)) c hc)
    filter_upwards [k1] with v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have k2 := hv hv0
    rw [dist_zero_right] at k2
    have k3 : m s (z + v) - m s z - wir (α s) (β s) v = (Q m z v s - (α s + β s * (conj v / v)))
        * v := by
      rw [wir_apply, Q]; field_simp
    rw [k3, norm_mul]; gcongr

end MLC.BersR
