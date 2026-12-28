/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SlodB
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Extension of holomorphic motions of finite sets

`finite_ext`: finitely many holomorphic functions on the unit disk without collisions extend, over
each smaller disk `|s| < r`, to a holomorphic family of
bijections of the plane. This is Chirka's construction: with `f_i(c) = F_i(g(c))`, where `g(c) = r
/ c` for `|c| ≥ 1`, one solves
`∂Bar w = Σ_i λ(|w - f_i|) ∂Bar f_i`, `w(∞) = z`; the solution with `z = F_i(0)` is `f_i`, and `H
s z = w_z(r / s)`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal ContDiff

namespace MLC.Slod
open TauCeti (conjWirtingerDeriv)

/-- **Cauchy-Pompeiu formula** for a smooth function that is holomorphic off the closed unit disk
and has the limit `a` at `∞`. -/
theorem pompeiu {f : ℂ → ℂ} {a : ℂ} (hf : ContDiff ℝ ∞ f) (hs : ∀ z, 1 < ‖z‖ → conjWirtingerDeriv f
    z 1 = 0) (hlim : Tendsto f (cocompact ℂ) (𝓝 a)) (z : ℂ) :
    f z = a + T (fun z => conjWirtingerDeriv f z 1) z := by
  set d : ℂ → ℂ := fun z => conjWirtingerDeriv f z 1
  have hd : ContDiff ℝ ∞ d :=
    contDiff_iff_contDiffAt.2 fun x => hf.contDiffAt.conjWirtingerDeriv_apply (by simp) 1
  have hc : HasCompactSupport d := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
      fun x hx => hs x (by simpa using hx)
  have h1 : ContDiff ℝ ∞ (T d) := by rw [T_eq]; exact hc.contDiff_cauchyTransform hd
  have h2 : Differentiable ℂ fun z => f z - T d z := fun x => by
    have k1 := (hf.differentiable (by simp)) x
    have k2 := (h1.differentiable (by simp)) x
    have k0 : DifferentiableAt ℝ (fun z => f z - T d z) x := k1.sub k2
    rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero k0,
        TauCeti.conjWirtingerDeriv_fun_sub k1 k2]
    have k3 : conjWirtingerDeriv (T d) x 1 = d x := by
      rw [T_eq]
      exact hc.conjWirtingerDeriv_cauchyTransform (hd.of_le (by simp)) x
    change conjWirtingerDeriv f x 1 - conjWirtingerDeriv (T d) x 1 = 0
    rw [k3, sub_self]
  have h3 : Tendsto (T d) (cocompact ℂ) (𝓝 0) := by
    rw [T_eq, ← Metric.cobounded_eq_cocompact]
    exact hc.tendsto_cauchyTransform_cobounded (hd.continuous.integrable_of_hasCompactSupport hc)
  have h4 := h2.apply_eq_of_tendsto_cocompact z (hlim.sub h3)
  rw [sub_zero] at h4
  rw [← h4]; ring

/-- a smooth map of the plane into a disk of radius less than `1` that is `c ↦ r / c` for `|c| ≥
1` -/
lemma exists_cut {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ (g : ℂ → ℂ) (ρ : ℝ), ρ < 1 ∧ ContDiff ℝ ∞ g
    ∧ (∀ c, ‖g c‖ ≤ ρ) ∧ (∀ c, 1 ≤ ‖c‖ → g c = r / c) := by
  set ϑ : ℝ := (1 + r) / 2 with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  let β : ContDiffBump (0 : ℂ) := ⟨ϑ, 1, hϑ0, by rw [hϑ]; linarith⟩
  refine ⟨fun c => ((1 - β c : ℝ) : ℂ) * (r * c⁻¹), r / ϑ, by rw [div_lt_one hϑ0]; linarith,
      contDiff_iff_contDiffAt.2 fun c => ?_, fun c => ?_, fun c hc => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hϑ0] with x hx
      rw [β.one_of_mem_closedBall hx]; simp
    · exact (ofRealCLM.contDiff.contDiffAt.comp c (contDiffAt_const.sub β.contDiffAt)).mul
        (contDiffAt_const.mul ((contDiffAt_inv ℂ hc).restrict_scalars ℝ))
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.2 β.le_one)]
    by_cases hc : c ∈ closedBall (0 : ℂ) ϑ
    · rw [β.one_of_mem_closedBall hc, sub_self, zero_mul]
      positivity
    · have h2 : ϑ < ‖c‖ := by simpa using hc
      rw [← div_eq_mul_inv]
      calc
        _ ≤ 1 * ‖(r : ℂ) / c‖ :=
          mul_le_mul_of_nonneg_right (by linarith [β.nonneg (x := c)]) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul, norm_div, norm_real, Real.norm_of_nonneg h0.le]; gcongr
  · have : β c = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact hc)
    simp [this, div_eq_mul_inv]

variable {ι : Type*} [Finite ι]

/-- finitely many functions without collisions have a positive distance on compact disks -/
lemma exists_sep {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (hne : ∀ i j, i ≠ j → ∀ s ∈ ball (0 : ℂ) 1, F i s ≠ F j s) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ δ > 0, ∀ i j, i ≠ j → ∀ s ∈ closedBall (0 : ℂ) ρ, δ ≤ ‖F i s - F j s‖ :=
  by
  let := Fintype.ofFinite ι
  have h1 :
    ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j → ∀ s ∈ closedBall (0 : ℂ) ρ, δ ≤ ‖F i s - F j s‖ :=
    fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
    rcases (closedBall (0 : ℂ) ρ).eq_empty_or_nonempty with he | hn
    · exact Eventually.of_forall fun _ _ s hs => by rw [he] at hs; exact hs.elim
    obtain ⟨s₀, hs₀, hm⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).exists_isMinOn hn
        (((hF i).continuousOn.sub (hF j).continuousOn).mono hsub).norm
    filter_upwards [Ioo_mem_nhdsGT
        (norm_pos_iff.2 (sub_ne_zero.2 (hne i j hij s₀ (hsub hs₀))))] with
      δ hδ _ s hs
    exact hδ.2.le.trans (hm hs)
  obtain ⟨δ, h2, h3⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (h1 i)).and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2⟩

/-- the cutoff `x ↦ max 0 (1 - x / δ)` -/
noncomputable def lam (δ x : ℝ) : ℝ := max 0 (1 - x / δ)

lemma lam_zero (δ : ℝ) : lam δ 0 = 1 := by simp [lam]
lemma lam_of_le {δ x : ℝ} (hδ : 0 < δ) (h : δ ≤ x) : lam δ x = 0 :=
  max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδ, one_mul]; exact h)
lemma lam_nonneg (δ x : ℝ) : 0 ≤ lam δ x := le_max_left _ _
lemma lam_le_one {δ x : ℝ} (hδ : 0 < δ) (h : 0 ≤ x) : lam δ x ≤ 1 :=
  max_le zero_le_one (by have := div_nonneg h hδ.le; linarith)
lemma lam_cont (δ : ℝ) : Continuous (lam δ) := by unfold lam; fun_prop
lemma norm_lam_mul_le {δ : ℝ} (hδ : 0 < δ) (w a : ℂ) {M : ℝ} (h : ‖a‖ ≤ M) :
    ‖(lam δ ‖w‖ : ℂ) * a‖ ≤ M :=
  by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (lam_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (lam_le_one hδ (norm_nonneg _))).trans h
lemma lam_lip {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : |lam δ x - lam δ y| ≤ |x - y| / δ := by
  have h := abs_max_sub_max_le_abs (1 - x / δ) (1 - y / δ) 0
  rw [show 1 - x / δ - (1 - y / δ) = -((x - y) / δ) by ring, abs_neg, abs_div, abs_of_pos hδ] at h
  rw [lam, lam, max_comm 0, max_comm 0]; exact h

lemma den_ne {r : ℝ} (hr0 : 0 < r) :
    ∀ s ∈ ball (0 : ℂ) r, ∀ ζ ∈ closedBall (0 : ℂ) 1, r - ‖s‖ ≤ ‖(r : ℂ) - s * ζ‖ :=
  fun s hs ζ hζ =>
  by
  have h1 : ‖s * ζ‖ ≤ ‖s‖ := by rw [norm_mul]; exact
          mul_le_of_le_one_right (norm_nonneg _) (by simpa using hζ)
  have h2 := norm_sub_norm_le (r : ℂ) (s * ζ)
  rw [norm_real, Real.norm_of_nonneg hr0.le] at h2; linarith

lemma hol_aux {r B ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) {b : ℂ → ℂ} (hb : Den B b) {s : ℂ}
    (hs : ‖s‖ < r)
    (hball : ∀ x ∈ ball s ε, ∀ ζ ∈ closedBall (0 : ℂ) 1, ε ≤ ‖(r : ℂ) - x * ζ‖) :
    DifferentiableAt ℂ (fun s => ∫ ζ in closedBall (0 : ℂ) 1, s / (r - s * ζ) * b ζ) s :=
  by
  have hB := hb.nonneg
  have hbm := hb.meas
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hm : ∀ x : ℂ, Measurable (fun ζ => x / (r - x * ζ) * b ζ) := fun x => by fun_prop
  have hm' : Measurable (fun ζ => r / (r - s * ζ) ^ 2 * b ζ) := by fun_prop
  have h1 :
    Integrable (fun ζ => s / (r - s * ζ) * b ζ) (volume.restrict (closedBall (0 : ℂ) 1)) :=
    by
    refine
      Integrable.mono' (g := fun _ => r / ε * B) (integrable_const _)
        (hm s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with ζ hζ
    rw [norm_mul, norm_div]
    exact
      mul_le_mul (div_le_div₀ hr0.le hs.le hε0 (hball s (mem_ball_self hε0) ζ hζ)) (hb.bd ζ)
        (norm_nonneg _) (by positivity)
  have h2 :
    ∀ᵐ ζ ∂(volume.restrict (closedBall (0 : ℂ) 1)),
      ∀ x ∈ ball s ε, ‖r / (r - x * ζ) ^ 2 * b ζ‖ ≤ r / ε ^ 2 * B :=
    by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with ζ hζ x hx
    have h1 := hball x hx ζ hζ
    rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr0.le]
    exact
      mul_le_mul
        (div_le_div_of_nonneg_left hr0.le (by positivity) (pow_le_pow_left₀ hε0.le h1 2))
        (hb.bd ζ) (norm_nonneg _) (by positivity)
  have h3 :
    ∀ᵐ ζ ∂(volume.restrict (closedBall (0 : ℂ) 1)),
      ∀ x ∈ ball s ε,
        HasDerivAt (fun x => x / (r - x * ζ) * b ζ) (r / (r - x * ζ) ^ 2 * b ζ) x :=
    by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with ζ hζ x hx
    have k2 : (r : ℂ) - x * ζ ≠ 0 := norm_pos_iff.1 (hε0.trans_le (hball x hx ζ hζ))
    have k3 : HasDerivAt (fun x : ℂ => (r : ℂ) - x * ζ) (-ζ) x := by
      simpa using ((hasDerivAt_id x).mul_const ζ).const_sub (r : ℂ)
    have k4 :
      HasDerivAt (fun x : ℂ => x / ((r : ℂ) - x * ζ))
        ((1 * (r - x * ζ) - x * -ζ) / (r - x * ζ) ^ 2) x :=
      (hasDerivAt_id x).fun_div k3 k2
    have k5 := k4.mul_const (b ζ)
    rwa [show 1 * ((r : ℂ) - x * ζ) - x * -ζ = r by ring] at k5
  exact
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hε0)
          (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) h1
          hm'.aestronglyMeasurable h2 (integrable_const _) h3).2.differentiableAt

/-- holomorphy in the parameter `s = r / c` of a Cauchy transform -/
lemma hol_int {r B : ℝ} (hr0 : 0 < r) {b : ℂ → ℂ} (hb : Den B b) (z : ℂ) :
    DifferentiableOn ℂ
      (fun s => z + (π : ℂ)⁻¹ * ∫ ζ in closedBall (0 : ℂ) 1, s / (r - s * ζ) * b ζ)
      (ball 0 r) :=
  by
  intro s hs
  have hs' : ‖s‖ < r := by simpa using hs
  refine
    DifferentiableAt.differentiableWithinAt
      (((hol_aux (ε := (r - ‖s‖) / 2) hr0 (by linarith) hb hs' fun x hx ζ hζ =>
                ?_).const_mul
            _).const_add
        _)
  have h1 : ‖x - s‖ < (r - ‖s‖) / 2 := by simpa [dist_eq_norm] using hx
  have h2 := norm_sub_norm_le x s
  have h3 := den_ne hr0 x (by rw [mem_ball_zero_iff]; linarith) ζ hζ
  linarith

/-- **Holomorphic motions of finite sets extend**, over each smaller disk. -/
theorem finite_ext {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (hne : ∀ i j, i ≠ j → ∀ s ∈ ball (0 : ℂ) 1, F i s ≠ F j s) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ H : ℂ → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (fun s => H s z) (ball 0 r)) ∧
        (∀ z, H 0 z = z) ∧
          (∀ s ∈ ball (0 : ℂ) r, Function.Bijective (H s)) ∧
            ∀ i, ∀ s ∈ ball (0 : ℂ) r, H s (F i 0) = F i s :=
  by
  let := Fintype.ofFinite ι
  obtain ⟨g, ρ, hρ, hg, hgρ, hgr⟩ := exists_cut hr0 hr1
  have hgb : ∀ c, g c ∈ ball (0 : ℂ) 1 := fun c => by
    rw [mem_ball_zero_iff]
    exact (hgρ c).trans_lt hρ
  obtain ⟨δ, hδ, hsep⟩ := exists_sep hF hne hρ
  let f : ι → ℂ → ℂ := fun i c => F i (g c)
  let d : ι → ℂ → ℂ := fun i c => conjWirtingerDeriv (f i) c 1
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => contDiff_iff_contDiffAt.2 fun c =>
    ((((hF i).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (hgb c))).restrict_scalars
        ℝ).comp c hg.contDiffAt
  have hd0 : ∀ i c, 1 < ‖c‖ → d i c = 0 := fun i c hc => by
    have h0 : c ≠ 0 := by rintro rfl; simp at hc; linarith
    have h1 : f i =ᶠ[𝓝 c] fun c => F i (r / c) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_norm (E :=
          ℂ))).mem_nhds hc] with x hx
      change F i (g x) = _; rw [hgr x (le_of_lt hx)]
    have h2 : DifferentiableAt ℂ (fun c : ℂ => F i (r / c)) c := by
      refine DifferentiableAt.comp c ((hF i).differentiableAt (isOpen_ball.mem_nhds ?_))
          ((differentiableAt_const _).div differentiableAt_id h0)
      rw [← hgr c hc.le]; exact hgb c
    change conjWirtingerDeriv (f i) c 1 = 0
    rw [h1.conjWirtingerDeriv_eq, h2.conjWirtingerDeriv_eq_zero]; rfl
  have hdc : ∀ i, Continuous (d i) := fun i => ((hf i).of_le (by
      simp)).continuous_conjWirtingerDeriv_apply 1
  have hdM : ∀ i, ∃ M, 0 ≤ M ∧ ∀ c, ‖d i c‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hdc i).bounded_above_of_compact_support (HasCompactSupport.intro
        (isCompact_closedBall (0 : ℂ) 1) fun x hx => hd0 i x (by simpa using hx))
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose M hM0 hM using hdM
  let Φ : ℂ → ℂ → ℂ := fun c w => ∑ i, (lam δ ‖w - f i c‖ : ℂ) * d i c
  have hfc : ∀ i, Continuous (f i) := fun i => (hf i).continuous
  have hΦ : Coef (∑ i, M i) (∑ i, M i / δ) Φ := by
    refine ⟨?_, fun c w => ?_, fun c w hc => ?_, fun c w w' => ?_⟩
    · refine continuous_finsetSum _ fun i _ => ?_
      exact (continuous_ofReal.comp ((lam_cont δ).comp (continuous_snd.sub ((hfc i).comp
          continuous_fst)).norm)).mul ((hdc i).comp continuous_fst)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact norm_lam_mul_le hδ _ _ (hM i c)
    · exact Finset.sum_eq_zero fun i _ => by rw [hd0 i c hc, mul_zero]
    · change ‖∑ i, (lam δ ‖w - f i c‖ : ℂ) * d i c - ∑ i, (lam δ ‖w' - f i c‖ : ℂ) * d i c‖ ≤ _
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← sub_mul, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs]
      have h1 := lam_lip hδ ‖w - f i c‖ ‖w' - f i c‖
      have h2 : |‖w - f i c‖ - ‖w' - f i c‖| ≤ ‖w - w'‖ := (abs_norm_sub_norm_le _ _).trans
          (le_of_eq (by congr 1; ring))
      calc
        _ ≤ ‖w - w'‖ / δ * M i :=
          mul_le_mul (h1.trans (by gcongr)) (hM i c) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  obtain ⟨W, hWc, hW, hWb, hWu⟩ := hΦ.exists_solution
  -- the given functions solve the equation
  have hfW : ∀ i, f i = W (F i 0) := fun i => by
    have h1 : ∀ c, Φ c (f i c) = d i c := fun c => by
      change ∑ j, (lam δ ‖f i c - f j c‖ : ℂ) * d j c = _
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h, sub_self,
          norm_zero, lam_zero, ofReal_one, one_mul]
      rw [lam_of_le hδ (hsep i j hj.symm (g c) (by simpa using hgρ c)), ofReal_zero, zero_mul]
    have hlim : Tendsto (f i) (cocompact ℂ) (𝓝 (F i 0)) := by
      have k1 : Tendsto g (cocompact ℂ) (𝓝 0) := by
        have k2 : Tendsto (fun c : ℂ => (r : ℂ) / c) (cocompact ℂ) (𝓝 0) := by
          have := (tendsto_inv₀_cobounded (α := ℂ)).const_mul (r : ℂ)
          rw [Metric.cobounded_eq_cocompact, mul_zero] at this
          exact this.congr fun c => (div_eq_mul_inv _ _).symm
        refine k2.congr' ?_
        rw [← Metric.cobounded_eq_cocompact]
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with c hc
        exact (hgr c hc).symm
      exact ((hF i).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self
          one_pos))).continuousAt.tendsto.comp k1
    have hK := (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn ((hF i).continuousOn.mono
        (closedBall_subset_ball hρ))
    obtain ⟨N, hN⟩ := hK.isBounded.exists_norm_le
    refine hWu _ _ (hfc i) ⟨N, fun c => hN _ ⟨g c, by simpa using hgρ c, rfl⟩⟩ fun c => ?_
    simp only [h1]
    exact pompeiu (hf i) (hd0 i) hlim c
  have hden : ∀ z, Den (∑ i, M i) fun ζ => Φ ζ (W z ζ) := fun z => hΦ.den (hWc z)
  let H : ℂ → ℂ → ℂ := fun s z => z + (π : ℂ)⁻¹ * ∫ ζ in closedBall (0 : ℂ) 1, s / (r - s * ζ)
      * Φ ζ (W z ζ)
  have hHW : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → ∀ z, H s z = W z (r / s) := fun s hs hs0 z => by
    rw [hW z (r / s), T]
    change z + _ = _
    congr 2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by rw [(hden z).supp ζ (by simpa
        using hζ), mul_zero]]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    change s / (r - s * ζ) * _ = (r / s - ζ)⁻¹ * _
    congr 1
    rw [show (r : ℂ) / s - ζ = (r - s * ζ) / s by field_simp, inv_div]
  have hH0 : ∀ z, H 0 z = z := fun z => by simp [H]
  refine ⟨H, fun z => ?_, hH0, fun s hs => ?_, fun i s hs => ?_⟩
  · exact hol_int hr0 (hden z) z
  · by_cases hs0 : s = 0
    · rw [hs0, show H 0 = id from funext hH0]; exact Function.bijective_id
    · rw [show H s = fun z => W z (r / s) from funext (hHW s hs hs0)]; exact hWb _
  · by_cases hs0 : s = 0
    · rw [hs0, hH0]
    · have hs' : ‖s‖ < r := by simpa using hs
      rw [hHW s hs hs0, ← hfW i]
      change F i (g (r / s)) = _
      have h1 : 1 ≤ ‖(r : ℂ) / s‖ := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, one_le_div (norm_pos_iff.2 hs0)]; exact
            hs'.le
      rw [hgr _ h1]; congr 1
      have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
      field_simp

end MLC.Slod
