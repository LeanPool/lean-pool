/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaussD
public import LeanPool.MandelbrotLocalConnectivity.GaussC

/-! # Gauss-Bonnet for the plane without finitely many points -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Gauss
open MLC.Cusp

variable {E : Finset ℂ} {e₀ : ℂ} {a R : ℝ}

/-- the cutoff: `1` away from small disks about `E` and inside a large disk about `e₀` -/
noncomputable def Ph (E : Finset ℂ) (e₀ : ℂ) (a R : ℝ) (z : ℂ) : ℝ :=
  ∑ e ∈ E, S a e z - S R e₀ z - (E.card - 1)

/-- the requirements on the radii -/
structure Rad (E : Finset ℂ) (e₀ : ℂ) (a R : ℝ) : Prop where
  a0 : 0 < a
  R0 : 0 < R
  sep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * a ≤ ‖e - e'‖
  far : ∀ e ∈ E, ‖e - e₀‖ + 2 * a < R

lemma S_one (ha : 0 < a) {e z : ℂ} (h : 2 * a ≤ ‖z - e‖) : S a e z = 1 := psi_one ha h
lemma S_zero (ha : 0 < a) {e z : ℂ} (h : ‖z - e‖ ≤ a) : S a e z = 0 := psi_zero ha h

lemma Rad.near (h : Rad E e₀ a R) {e z : ℂ} (he : e ∈ E) (hz : ‖z - e‖ ≤ 2 * a) :
    Ph E e₀ a R z = S a e z := by
  classical
  have h1 : ∀ e' ∈ E.erase e, S a e' z = 1 := fun e' he' =>
    S_one h.a0
      (by
        have h2 :=
          h.sep e he e' (Finset.mem_of_mem_erase he') (Finset.ne_of_mem_erase he').symm
        have h3 := norm_sub_le_norm_sub_add_norm_sub e z e'
        rw [norm_sub_rev e z] at h3; linarith)
  have h4 : S R e₀ z = 0 :=
    S_zero h.R0
      (by
        have := norm_sub_le_norm_sub_add_norm_sub z e e₀
        linarith [h.far e he])
  rw [Ph, ← Finset.add_sum_erase _ _ he, Finset.sum_congr rfl h1, h4, Finset.sum_const,
    Finset.card_erase_of_mem he, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.2 ⟨e, he⟩)]
  push_cast; ring

lemma Rad.away (h : Rad E e₀ a R) {z : ℂ} (hz : ∀ e ∈ E, 2 * a ≤ ‖z - e‖) :
    Ph E e₀ a R z = 1 - S R e₀ z := by
  rw [Ph, Finset.sum_congr rfl fun e he => S_one h.a0 (hz e he), Finset.sum_const,
    nsmul_eq_mul];
  ring

lemma Rad.mem (h : Rad E e₀ a R) (z : ℂ) : 0 ≤ Ph E e₀ a R z ∧ Ph E e₀ a R z ≤ 1 := by
  by_cases hz : ∃ e ∈ E, ‖z - e‖ ≤ 2 * a
  · obtain ⟨e, he, hz⟩ := hz
    rw [h.near he hz]; exact psi_mem _ _
  · push Not at hz
    rw [h.away fun e he => (hz e he).le]
    have := psi_mem R ‖z - e₀‖
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩

lemma Rad.cd (h : Rad E e₀ a R) : ContDiff ℝ 1 (Ph E e₀ a R) :=
  ((ContDiff.sum fun e _ => (S_cd h.a0 e).of_le one_le_two).sub
        ((S_cd h.R0 e₀).of_le one_le_two)).sub
    contDiff_const

lemma Rad.supp (h : Rad E e₀ a R) :
    tsupport (Ph E e₀ a R) ⊆ closedBall e₀ (2 * R) ∩ {z | ∀ e ∈ E, a ≤ ‖z - e‖} :=
  by
  have hcl : IsClosed {z : ℂ | ∀ e ∈ E, a ≤ ‖z - e‖} :=
    by
    simp only [ofPred_forall]
    exact isClosed_biInter fun e _ => isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (fun z hz => ⟨?_, fun e he => ?_⟩) (isClosed_closedBall.inter hcl)
  · rw [mem_closedBall_iff_norm]; by_contra! h1
    refine hz ?_
    rw [h.away fun e he => ?_, S_one h.R0 h1.le, sub_self]
    have h2 := norm_sub_le_norm_sub_add_norm_sub z e e₀
    have := h.far e he; have := h.R0; linarith
  · by_contra! h1
    exact hz (by rw [h.near he (by have := h.a0; linarith), S_zero h.a0 h1.le])

lemma Rad.supp_sub (h : Rad E e₀ a R) : tsupport (Ph E e₀ a R) ⊆ (E : Set ℂ)ᶜ := fun z hz hzE => by
  have := (h.supp hz).2 z hzE
  rw [sub_self, norm_zero] at this; linarith [h.a0]

lemma Rad.cpt (h : Rad E e₀ a R) : HasCompactSupport (Ph E e₀ a R) :=
  (isCompact_closedBall e₀ (2 * R)).of_isClosed_subset (isClosed_tsupport _)
    (h.supp.trans inter_subset_left)

lemma W_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    W (fun x => ∑ i ∈ s, f i x) z = ∑ i ∈ s, W (f i) z :=
  by
  rw [W, fderiv_fun_sum hf]
  simp only [W, Finset.sum_sub_distrib, sum_apply, ← Finset.mul_sum]; push_cast; rfl

lemma W_sub {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) : W (fun x => u x - v x) z = W u z - W v z := by
  rw [W, W, W, fderiv_fun_sub hu hv]; simp only [sub_apply]; push_cast; ring

lemma Rad.W_Ph (h : Rad E e₀ a R) (z : ℂ) :
    conj (W (Ph E e₀ a R) z) = ∑ e ∈ E, conj (W (S a e) z) - conj (W (S R e₀) z) :=
  by
  have h1 : ∀ e, DifferentiableAt ℝ (S a e) z := fun e =>
    (S_cd h.a0 e).differentiable two_ne_zero z
  have h2 : DifferentiableAt ℝ (S R e₀) z := (S_cd h.R0 e₀).differentiable two_ne_zero z
  have e1 : W (Ph E e₀ a R) z = ∑ e ∈ E, W (S a e) z - W (S R e₀) z :=
    by
    have h3 : DifferentiableAt ℝ (fun x => ∑ e ∈ E, S a e x) z :=
      DifferentiableAt.fun_sum fun e _ => h1 e
    rw [show Ph E e₀ a R = fun x => (∑ e ∈ E, S a e x - S R e₀ x) - (E.card - 1) from rfl,
      W_sub_const, W_sub h3 h2, W_sum _ fun e _ => h1 e]
  rw [e1, map_sub, map_sum]

/-- `∫ φ λ²` as a sum over the circles -/
lemma Rad.main (hU : CoverFacts.PlaneUnif) (hE : (E : Set ℂ).Nontrivial)
    (h : Rad E e₀ a R) :
    (∀ e ∈ E, Integrable fun z => conj (W (S a e) z) * V E z) ∧
      (Integrable fun z => conj (W (S R e₀) z) * V E z) ∧
        ((∫ z, Ph E e₀ a R z * lam (E : Set ℂ)ᶜ z ^ 2 : ℝ) : ℂ) =
          (∫ z, conj (W (S R e₀) z) * V E z) - ∑ e ∈ E, ∫ z, conj (W (S a e) z) * V E z :=
  by
  have hf := E.finite_toSet
  have hX : IsOpen (E : Set ℂ)ᶜ := hf.isClosed.isOpen_compl
  have hV : ∀ z ∈ (E : Set ℂ)ᶜ, ContDiffAt ℝ 1 (V E) z := fun z hz =>
    (lam_facts hU hf hE hz).2.1
  have hVc : ContinuousOn (V E) (E : Set ℂ)ᶜ := fun z hz =>
    (hV z hz).continuousAt.continuousWithinAt
  have hcs :
    ∀ {b : ℝ} (hb : 0 < b) (e : ℂ), HasCompactSupport fun z => conj (W (S b e) z) :=
    fun {b} hb e =>
    (isCompact_closedBall e (2 * b)).of_isClosed_subset (isClosed_tsupport _) fun z hz =>
      mem_closedBall_iff_norm.2 (tsupport_WS hb e hz).2
  have hcc : ∀ {b : ℝ} (hb : 0 < b) (e : ℂ), Continuous fun z => conj (W (S b e) z) :=
    fun hb e => Complex.continuous_conj.comp (cont_W ((S_cd hb e).of_le one_le_two))
  have i1 : ∀ e ∈ E, Integrable fun z => conj (W (S a e) z) * V E z := fun e he =>
    int_mul hX (hcc h.a0 e) hVc (hcs h.a0 e) fun z hz hzE =>
      by
      obtain ⟨h1, h2⟩ := tsupport_WS h.a0 e hz
      have h3 : z ≠ e := fun h4 => by rw [h4, sub_self, norm_zero] at h1; linarith [h.a0]
      linarith [h.sep z hzE e he h3, h.a0]
  have i2 : Integrable fun z => conj (W (S R e₀) z) * V E z :=
    int_mul hX (hcc h.R0 e₀) hVc (hcs h.R0 e₀) fun z hz hzE => by
      linarith [(tsupport_WS h.R0 e₀ hz).1, h.far z hzE, h.a0]
  refine ⟨i1, i2, ?_⟩
  have h1 := by_parts hX h.cd h.cpt h.supp_sub hV
  have h2 :
    ∀ z,
      (Ph E e₀ a R z : ℂ) * (fderiv ℝ (V E) z 1 + I * fderiv ℝ (V E) z I) =
        ((Ph E e₀ a R z * lam (E : Set ℂ)ᶜ z ^ 2 : ℝ) : ℂ) :=
    fun z => by
    by_cases hz : z ∈ (E : Set ℂ)ᶜ
    · rw [(lam_facts hU hf hE hz).2.2.2, ofReal_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h3 => hz (h.supp_sub h3)]; simp
  simp_rw [h2, h.W_Ph, sub_mul, Finset.sum_mul] at h1
  rw [integral_complex_ofReal, integral_sub (integrable_finsetSum _ i1) i2,
    integral_finsetSum _ i1] at h1
  rw [h1]; ring

lemma circle_tendsto {ι : Type*} {l : Filter ι} {b : ι → ℝ} {e : ℂ} {F : ℂ → ℂ}
    (hb : ∀ᶠ k in l, 0 < b k ∧ Integrable fun z => conj (W (S (b k) e) z) * F z)
    (h :
      ∀ ε > 0,
        ∀ᶠ k in l, ∀ z, b k ≤ ‖z - e‖ → ‖z - e‖ ≤ 2 * b k → ‖(z - e) * F z + 1‖ ≤ ε) :
    Tendsto (fun k => ∫ z, conj (W (S (b k) e) z) * F z) l (𝓝 (-(2 * π))) :=
  by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := Real.pi_pos
  filter_upwards [hb, h (ε / (4 * π)) (by positivity)] with k h1 h2
  rw [dist_eq_norm, sub_neg_eq_add]
  refine (circle_est h1.1 h1.2 h2).trans_lt ?_
  have : 2 * π * (ε / (4 * π)) = ε / 2 := by field_simp; norm_num
  linarith

/-- the radii `1/(k+1)` and `k + 1` -/
lemma rad_ev (E : Finset ℂ) (e₀ : ℂ) :
    ∀ᶠ k : ℕ in atTop, Rad E e₀ (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) :=
  by
  have t1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 :
    ∀ᶠ k : ℕ in atTop, ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * (1 / ((k : ℝ) + 1)) ≤ ‖e - e'‖ :=
    by
    refine (Finset.eventually_all E).2 fun e _ => (Finset.eventually_all E).2 fun e' _ => ?_
    by_cases h : e = e'
    · exact Eventually.of_forall fun k h' => absurd h h'
    · have := t1.const_mul 4
      rw [mul_zero] at this
      filter_upwards [this.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 h))] with k hk
        _ using hk.le
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ e ∈ E, ‖e - e₀‖ + 2 < (k : ℝ) + 1 :=
    (Finset.eventually_all E).2 fun e _ => t2.eventually_gt_atTop _
  filter_upwards [h1, h2] with k h1 h2
  have h3 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  exact ⟨by positivity, by positivity, h1, fun e he => by linarith [h2 e he]⟩

/-- **Gauss-Bonnet**: the plane without `n ≥ 2` points has hyperbolic area `2π(n - 1)` -/
theorem area (hU : CoverFacts.PlaneUnif) (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) :
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) =
      ENNReal.ofReal (2 * π * (E.card - 1)) :=
  by
  obtain ⟨e₀, h0⟩ := hE.nonempty
  have h0 : e₀ ∈ E := h0
  have hf := E.finite_toSet
  have hX : IsOpen (E : Set ℂ)ᶜ := hf.isClosed.isOpen_compl
  set a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  set R : ℕ → ℝ := fun k => (k : ℝ) + 1
  have t1 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hrad : ∀ᶠ k in atTop, Rad E e₀ (a k) (R k) := rad_ev E e₀
  set f : ℂ → ℝ := fun z => lam (E : Set ℂ)ᶜ z ^ 2 with hfd
  have c1 :
    ∀ e ∈ E, Tendsto (fun k => ∫ z, conj (W (S (a k) e) z) * V E z) atTop (𝓝 (-(2 * π))) :=
    fun e he =>
    by
    refine
      circle_tendsto (hrad.mono fun k hk => ⟨hk.a0, (hk.main hU hE).1 e he⟩) fun ε hε => ?_
    have h1 := Metric.tendsto_nhds.1 (tendsto_puncture hU hf hE he) ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, h1⟩ := h1
    have h2 := t1.const_mul 2
    rw [mul_zero] at h2
    filter_upwards [hrad, h2.eventually_lt_const hδ] with k hk h2 z h3 h4
    have :=
      h1 (y := z) (by rw [dist_eq_norm]; linarith) fun h5 => by
        rw [mem_singleton_iff.1 h5, sub_self, norm_zero] at h3; linarith [hk.a0]
    rw [dist_eq_norm, sub_neg_eq_add] at this; exact this.le
  have c2 : Tendsto (fun k => ∫ z, conj (W (S (R k) e₀) z) * V E z) atTop (𝓝 (-(2 * π))) :=
    by
    refine
      circle_tendsto (hrad.mono fun k hk => ⟨hk.R0, (hk.main hU hE).2.1⟩) fun ε hε => ?_
    have h1 := Metric.tendsto_nhds.1 (tendsto_infty hU hf hE h0) ε hε
    rw [← comap_dist_right_atTop e₀, eventually_comap, eventually_atTop] at h1
    obtain ⟨r, h1⟩ := h1
    filter_upwards [t2.eventually_ge_atTop r] with k hk z h3 h4
    have := h1 _ (hk.trans h3) z (dist_eq_norm _ _)
    rw [dist_eq_norm, sub_neg_eq_add] at this; exact this.le
  have lim :
    Tendsto (fun k => ∫ z, Ph E e₀ (a k) (R k) z * f z) atTop (𝓝 (2 * π * (E.card - 1))) :=
    by
    have h1 := c2.sub (tendsto_finsetSum E c1)
    have h2 :
      -(2 * (π : ℂ)) - ∑ _e ∈ E, -(2 * (π : ℂ)) = ((2 * π * (E.card - 1) : ℝ) : ℂ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    rw [h2] at h1
    have h3 := (Complex.continuous_re.tendsto _).comp h1
    rw [ofReal_re] at h3
    refine h3.congr' (hrad.mono fun k hk => ?_)
    rw [Function.comp_apply, ← (hk.main hU hE).2.2, ofReal_re]
      -- the integrals as `lintegral`
  have hfc : ContinuousOn f (E : Set ℂ)ᶜ := fun z hz =>
    by
    have h1 := (lam_facts hU hf hE hz)
    have h2 : (fun y => Real.exp (Real.log (lam (E : Set ℂ)ᶜ y)) ^ 2) =ᶠ[𝓝 z] f :=
      by
      filter_upwards [hX.mem_nhds hz] with y hy
      rw [Real.exp_log (lam_facts hU hf hE hy).1]
    exact ((h1.2.2.1.continuousAt.rexp.pow 2).congr h2).continuousWithinAt
  have hlint :
    ∀ᶠ k in atTop,
      ENNReal.ofReal (∫ z, Ph E e₀ (a k) (R k) z * f z) =
        ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z) :=
    by
    filter_upwards [hrad] with k hk
    have hc : Continuous fun z => Ph E e₀ (a k) (R k) z * f z :=
      by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (Ph E e₀ (a k) (R k))
      · exact
          hk.cd.continuous.continuousAt.mul
            (hfc.continuousAt (hX.mem_nhds (hk.supp_sub hz)))
      · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [ofReal_integral_eq_lintegral_ofReal
        (hc.integrable_of_hasCompactSupport hk.cpt.mul_right)
        (Eventually.of_forall fun z => mul_nonneg (hk.mem z).1 (sq_nonneg _)),
      setLIntegral_eq_of_support_subset fun z hz =>
        hk.supp_sub (subset_tsupport _ fun h1 => hz (by simp [h1]))]
  have lim' :
    Tendsto (fun k => ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z))
      atTop (𝓝 (ENNReal.ofReal (2 * π * (E.card - 1)))) :=
    (ENNReal.tendsto_ofReal lim).congr' hlint
  refine le_antisymm ?_ (le_of_tendsto lim' ?_)
  · rw [← lim'.liminf_eq]
    have h1 :
      ∀ᵐ z ∂(volume.restrict (E : Set ℂ)ᶜ),
        ENNReal.ofReal (f z) =
          liminf (fun k => ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z)) atTop :=
      by
      filter_upwards [ae_restrict_mem hX.measurableSet] with z hz
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      have h2 : ∀ᶠ k in atTop, ∀ e ∈ E, 2 * a k < ‖z - e‖ :=
        (Finset.eventually_all E).2 fun e he =>
          by
          have h3 := t1.const_mul 2
          rw [mul_zero] at h3
          exact
            h3.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 fun h4 => hz (h4 ▸ he)))
      filter_upwards [hrad, h2, t2.eventually_ge_atTop ‖z - e₀‖] with k hk h2 h3
      rw [hk.away fun e he => (h2 e he).le, S_zero hk.R0 h3, sub_zero, one_mul]
    rw [lintegral_congr_ae h1]
    have hPc : ∀ k, Continuous (Ph E e₀ (a k) (R k)) := fun k =>
      by
      have : ∀ b e, Continuous (S b e) := fun b e =>
        (psi_cd b).continuous.comp (by fun_prop)
      exact
        ((continuous_finsetSum _ fun e _ => this _ e).sub (this _ _)).sub continuous_const
    exact
      lintegral_liminf_le' fun k =>
        ((hPc k).aemeasurable.mul (hfc.aemeasurable hX.measurableSet)).ennreal_ofReal
  · filter_upwards [hrad] with k hk
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hk.mem z).2

end MLC.Gauss
