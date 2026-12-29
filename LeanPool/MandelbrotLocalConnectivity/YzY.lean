/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzK
public import LeanPool.MandelbrotLocalConnectivity.BersRB
public import LeanPool.MandelbrotLocalConnectivity.GehrB

/-! # Divergent sums of capacities, for quasiconformal rings with multiplicity

* `ac_glue`: a locally absolutely continuous function on a segment is absolutely continuous;
  `vline`: a metrically quasiconformal map is absolutely continuous on almost all vertical
  segments;
* **`ring_sum`**: `F` a continuum, `K ⊆ O` compact and open, `Z k : V k → ℂ` with `F ⊆ V k`, `Z k
  '' F ⊆ K`, `Z k ∉ O` on the frontier of `V k`; over the ring `O \ K` the map `Z k` is locally
  metrically quasiconformal with one constant and has at most
  `N k` points in each fiber; the rings `(Z k)⁻¹(O \ K)` are disjoint. If `F` is not a point, then
  `∑ 1 / N k` converges. (`ring_sum₀`: for `F` that is not on a vertical line.) -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace MLC.Yoc
open MLC.Gehr

/-! ## 1. Absolute continuity on lines -/

lemma ac_union {u : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h1 :
  AbsolutelyContinuousOnInterval u a b) (h2 : AbsolutelyContinuousOnInterval u b c)
  : AbsolutelyContinuousOnInterval u a c := by
  have i1 := h1.intervalIntegrable_deriv; have i2 := h2.intervalIntegrable_deriv
  have h3 := (i1.trans i2).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h4 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u a) a c := (LipschitzWith.const (u
    a)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (h4.add h3).congr fun y hy => ?_
  rw [uIcc_of_le (hab.trans hbc)] at hy
  change u a + ∫ v in a..y, deriv u v = u y
  rcases le_total y b with h | h
  · have hsub : uIcc a y ⊆ uIcc a b := by
      rw [uIcc_of_le hy.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl h
    rw [(h1.mono hsub).integral_deriv_eq_sub]
    ring
  · have h5 : AbsolutelyContinuousOnInterval u b y :=
    h2.mono (by rw [uIcc_of_le h, uIcc_of_le hbc]; exact Icc_subset_Icc le_rfl hy.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 h5.intervalIntegrable_deriv,
      h1.integral_deriv_eq_sub, h5.integral_deriv_eq_sub]; ring

/-- **gluing** -/
theorem ac_glue {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ p q : ℝ, p < x ∧ x < q ∧ AbsolutelyContinuousOnInterval u p q) :
    AbsolutelyContinuousOnInterval u a b :=
  by
  choose! p q hp hq hac using h
  obtain ⟨t, t0, tm, ⟨m, hm⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab (c := fun x : Icc a b =>
      Subtype.val ⁻¹' Ioo (p x) (q x)) (fun x => isOpen_Ioo.preimage continuous_subtypeVal)
      fun x _ => mem_iUnion.2 ⟨x, hp x x.property, hq x x.property⟩
  have key : ∀ n, AbsolutelyContinuousOnInterval u a (t n : ℝ) := fun n => by
    induction n with
    | zero => rw [t0]
    | succ n ih =>
      have h2 : (t n : ℝ) ≤ t (n + 1) := tm n.le_succ
      obtain ⟨x, hx⟩ := ht n
      have e1 : (t n : ℝ) ∈ Ioo (p x) (q x) := hx ⟨le_rfl, tm n.le_succ⟩
      have e2 : (t (n + 1) : ℝ) ∈ Ioo (p x) (q x) := hx ⟨tm n.le_succ, le_rfl⟩
      exact ac_union (t n).property.1 h2 ih ((hac x x.property).mono (by
        rw [uIcc_of_le h2, uIcc_of_le ((hp x x.property).trans (hq x x.property)).le];
              exact Icc_subset_Icc e1.1.le e2.2.le))
  have := key m
  rwa [hm m le_rfl] at this

/-- vertical lines -/
lemma vline {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ} (h : MQc N ψ H) {z₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) :
    ∀ᵐ x : ℝ,
      |x - z₀.re| ≤ s →
        AbsolutelyContinuousOnInterval (fun y : ℝ => ψ (x + y * I)) (z₀.im - s)
          (z₀.im + s) :=
  by
  have e0 : (rotI.symm z₀).im = -z₀.re ∧ (rotI.symm z₀).re = z₀.im :=
    by
    have h1 : I * rotI.symm z₀ = z₀ := rotI.apply_symm_apply z₀
    have h2 := congrArg re h1; have h3 := congrArg im h1
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_sub] at h2 h3
    exact ⟨by linarith, h3⟩
  have h1 := h.rot.ac_line (z₀ := rotI.symm z₀) hs (by
        intro z hz
        exact hB (by rwa [mem_closedBall, ← rotI.dist_map, rotI.apply_symm_apply] at hz))
  rw [e0.1, e0.2] at h1
  filter_upwards [(Measure.measurePreserving_neg
          (volume : Measure ℝ)).quasiMeasurePreserving.ae
      h1] with
    x hx hxs
  have h2 := hx (by rwa [show -x - -z₀.re = -(x - z₀.re) by ring, abs_neg])
  refine h2.congr fun y _ => ?_
  change ψ (rotI (ln (-x) y)) = _
  congr 1
  rw [rotI_apply, ln]; push_cast
  linear_combination (-(x : ℂ)) * I_mul_I

lemma vert_mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ)) volume volume := by
  have e : (fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ)) = measurableEquivRealProd.symm := by
    funext p; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  rw [e]; exact Complex.volume_preserving_equiv_real_prod.symm

/-- the derivative of a Lipschitz function of a curve -/
lemma lip_deriv {g : ℂ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {w : ℝ → ℂ} {w' : ℂ} {y : ℝ}
    (hw : HasDerivAt w w' y) : |deriv (fun y => g (w y)) y| ≤ L * ‖w'‖ := by
  rw [← Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ L * η ≤ ε := ⟨ε / (L + 1), by positivity,
      by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [NNReal.coe_nonneg L]⟩
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [hw.isLittleO.bound hη] with s hs
  have h5 := hg.dist_le_mul (w s) (w y)
  rw [Real.dist_eq, dist_eq_norm] at h5
  rw [Real.norm_eq_abs]
  refine h5.trans ?_
  have h6 : ‖w s - w y‖ ≤ (‖w'‖ + η) * ‖s - y‖ := by
    calc ‖w s - w y‖ = ‖(w s - w y - (s - y) • w') + (s - y) • w'‖ := by rw [sub_add_cancel]
      _ ≤ η * ‖s - y‖ + ‖s - y‖ * ‖w'‖ := (norm_add_le _ _).trans (add_le_add hs (by rw
          [norm_smul]))
      _ = _ := by ring
  calc (L : ℝ) * ‖w s - w y‖ ≤ L * ((‖w'‖ + η) * ‖s - y‖) :=
      mul_le_mul_of_nonneg_left h6 (NNReal.coe_nonneg L)
    _ = (L * ‖w'‖ + L * η) * ‖s - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- a cutoff function that is constant near `K` and near the complement of `O` -/
lemma cutoff' {K O : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ (g : ℂ → ℝ) (L : ℝ≥0),
      LipschitzWith L g ∧
        (∀ y ∈ K, ∀ᶠ y' in 𝓝 y, g y' = 1) ∧ ∀ y, y ∉ O → ∀ᶠ y' in 𝓝 y, g y' = 0 :=
  by
  obtain ⟨h, L, hL, -, h1, h0⟩ := cutoff hK hne hO hKO
  refine ⟨fun y => max (min (3 * h y - 1) 1) 0, 3 * L, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine
      LipschitzWith.max_const
        (LipschitzWith.min_const (LipschitzWith.of_dist_le_mul fun x y => ?_) 1) 0
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h2 ⊢
    rw [show 3 * h x - 1 - (3 * h y - 1) = 3 * (h x - h y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · filter_upwards [hL.continuous.continuousAt.eventually_mem
        (Ioi_mem_nhds (show 2 / 3 < h y by rw [h1 y hy]; norm_num))] with y' hy'
    have hy' : 2 / 3 < h y' := hy'
    rw [min_eq_right (by linarith), max_eq_left zero_le_one]
  · filter_upwards [hL.continuous.continuousAt.eventually_mem
        (Iio_mem_nhds (show h y < 1 / 3 by rw [h0 y hy]; norm_num))] with y' hy'
    have hy' : h y' < 1 / 3 := hy'
    exact max_eq_right ((min_le_left _ _).trans (by linarith))

/-! ## 2. One ring -/

section one
variable {O K V : Set ℂ} {Z : ℂ → ℂ} {H : ℝ} {g : ℂ → ℝ} {L : ℝ≥0}

/--
`u = g ∘ Z` on `V`, `0` elsewhere, is locally constant or `g ∘ Z` with `Z` quasiconformal -/
lemma local_form (hV : IsOpen V) (hZ : ContinuousOn Z (closure V))
    (hfr : ∀ z ∈ frontier V, Z z ∉ O)
    (hqc : ∀ z ∈ V, Z z ∈ O → Z z ∉ K → ∃ ε > 0, MQc (ball z ε) Z H)
    (h1 : ∀ y ∈ K, ∀ᶠ y' in 𝓝 y, g y' = 1) (h0 : ∀ y, y ∉ O → ∀ᶠ y' in 𝓝 y, g y' = 0)
    (hO : IsOpen O) (hK : IsClosed K) (z : ℂ) :
    ∃ ε > 0,
      (∃ C : ℝ, ∀ w ∈ ball z ε, V.indicator (fun z => g (Z z)) w = C) ∨
        (ball z ε ⊆ V ∩ Z ⁻¹' (O \ K) ∧ MQc (ball z ε) Z H) :=
  by
  by_cases hc : z ∈ closure V
  swap
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hc
    exact
      ⟨ε, hε,
        Or.inl ⟨0, fun w hw => indicator_of_notMem (fun h2 => h hw (subset_closure h2)) _⟩⟩
  by_cases hzO : Z z ∉ O
  · have h2 := (hZ z hc).eventually (h0 _ hzO)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h2)
    refine ⟨ε, hε, Or.inl ⟨0, fun w hw => ?_⟩⟩
    by_cases hwV : w ∈ V
    · rw [indicator_of_mem hwV]; exact h3 w hw (subset_closure hwV)
    · exact indicator_of_notMem hwV _
  rw [not_not] at hzO
  have hzV : z ∈ V := by
    by_contra h; exact hfr z (by rw [hV.frontier_eq]; exact ⟨hc, h⟩) hzO
  have hZc : ContinuousAt Z z := (hZ.mono subset_closure).continuousAt (hV.mem_nhds hzV)
  by_cases hzK : Z z ∈ K
  · obtain ⟨ε, hε, h3⟩ :=
      Metric.eventually_nhds_iff_ball.1
        ((hZc.eventually (h1 _ hzK)).and (hV.mem_nhds hzV : ∀ᶠ w in 𝓝 z, w ∈ V))
    exact
      ⟨ε, hε,
        Or.inl ⟨1, fun w hw => by rw [indicator_of_mem (h3 w hw).2]; exact (h3 w hw).1⟩⟩
  · obtain ⟨ε₁, hε₁, hq⟩ := hqc z hzV hzO hzK
    obtain ⟨ε₂, hε₂, h3⟩ :=
      Metric.eventually_nhds_iff_ball.1
        ((hZc.eventually_mem ((hO.sdiff hK).mem_nhds ⟨hzO, hzK⟩)).and
          (hV.mem_nhds hzV : ∀ᶠ w in 𝓝 z, w ∈ V))
    have hsub := ball_subset_ball (x := z) (min_le_left ε₁ ε₂)
    exact
      ⟨min ε₁ ε₂, by positivity,
        Or.inr
          ⟨fun w hw =>
            ⟨(h3 w (ball_subset_ball (min_le_right _ _) hw)).2,
              (h3 w (ball_subset_ball (min_le_right _ _) hw)).1⟩,
            isOpen_ball, hq.cont.mono hsub, hq.inj.mono hsub, fun w hw =>
            hq.met w (hsub hw)⟩⟩

lemma u_cont {u : ℂ → ℝ} (hg : LipschitzWith L g) (hu : ∀ w ∈ V, u w = g (Z w))
    (h :
      ∀ z,
        ∃ ε > 0,
          (∃ C : ℝ, ∀ w ∈ ball z ε, u w = C) ∨
            (ball z ε ⊆ V ∩ Z ⁻¹' (O \ K) ∧ MQc (ball z ε) Z H)) :
    Continuous u :=
  continuous_iff_continuousAt.2 fun z =>
    by
    obtain ⟨ε, hε, ⟨C, hC⟩ | ⟨h1, h2⟩⟩ := h z
    · exact
        (continuousAt_const (y := C)).congr
          (by filter_upwards [ball_mem_nhds z hε] with w hw using (hC w hw).symm)
    · exact
        (hg.continuous.continuousAt.comp (h2.cont.continuousAt (ball_mem_nhds z hε))).congr
          (by filter_upwards [ball_mem_nhds z hε] with w hw using (hu w (h1 hw).1).symm)

/--
`u` is absolutely continuous on almost all vertical segments, with derivative bounded by `|DZ|`
over the ring
-/
lemma u_lines {u : ℂ → ℝ} (hg : LipschitzWith L g) (hu : ∀ w ∈ V, u w = g (Z w))
    (h :
      ∀ z,
        ∃ ε > 0,
          (∃ C : ℝ, ∀ w ∈ ball z ε, u w = C) ∨
            (ball z ε ⊆ V ∩ Z ⁻¹' (O \ K) ∧ MQc (ball z ε) Z H))
    {R : ℝ} (hR : 0 < R) :
    (∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => u (x + y * I)) (-R) R) ∧
      ∀ᵐ x : ℝ,
        ∀ᵐ y : ℝ,
          |deriv (fun y : ℝ => u (x + y * I)) y| ≤
            {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z}.indicator
              (fun z => L * ‖fderiv ℝ Z z‖) (x + y * I) :=
  by
  choose ε hε h using h
  obtain ⟨S, hS, hcov⟩ :=
    TopologicalSpace.countable_cover_nhds (f := fun z => ball z (ε z / 8)) fun z =>
      ball_mem_nhds z (by have := hε z; positivity)
  have hin :
    ∀ (x y : ℝ) (z : ℂ),
      |x - z.re| ≤ ε z / 4 → |y - z.im| ≤ ε z / 4 → (x + y * I : ℂ) ∈ ball z (ε z) :=
    fun x y z h1 h2 =>
    by
    have h3 := norm_le_abs_re_add_abs_im ((x + y * I : ℂ) - z)
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add] at h3
    rw [mem_ball_iff_norm]; linarith [hε z]
  have hmem : ∀ (x y : ℝ), ∃ z ∈ S, |x - z.re| < ε z / 8 ∧ |y - z.im| < ε z / 8 :=
    fun x y =>
    by
    have h1 : (x + y * I : ℂ) ∈ ⋃ z ∈ S, ball z (ε z / 8) := by rw [hcov]; trivial
    obtain ⟨z, hz, h2⟩ := mem_iUnion₂.1 h1
    rw [mem_ball_iff_norm] at h2
    have h3 := (abs_re_le_norm _).trans_lt h2; have h4 := (abs_im_le_norm _).trans_lt h2
    refine ⟨z, hz, by simpa using h3, by simpa using h4⟩
  constructor
  · have hA :
      ∀ᵐ x : ℝ,
        ∀ z ∈ S,
          MQc (ball z (ε z)) Z H →
            |x - z.re| ≤ ε z / 4 →
              AbsolutelyContinuousOnInterval (fun y : ℝ => Z (x + y * I)) (z.im - ε z / 4)
                (z.im + ε z / 4) :=
      (ae_ball_iff hS).2 fun z _ =>
        by
        by_cases hq : MQc (ball z (ε z)) Z H
        · filter_upwards [vline hq (z₀ := z) (s := ε z / 4) (by have := hε z; positivity)
              (closedBall_subset_ball (by linarith [hε z]))] with
            x hx _ using hx
        · exact Eventually.of_forall fun x h1 => absurd h1 hq
    filter_upwards [hA] with x hx
    refine ac_glue (by linarith) fun y _ => ?_
    obtain ⟨z, hz, h1, h2⟩ := hmem x y
    have hεz := hε z
    rw [abs_lt] at h2
    refine ⟨z.im - ε z / 4, z.im + ε z / 4, by linarith, by linarith, ?_⟩
    have h3 :
      ∀ y' ∈ uIcc (z.im - ε z / 4) (z.im + ε z / 4), (x + y' * I : ℂ) ∈ ball z (ε z) :=
      fun y' hy' => by
      rw [uIcc_of_le (by linarith)] at hy'
      exact
        hin x y' z (by linarith) (by rw [abs_le]; constructor <;> linarith [hy'.1, hy'.2])
    rcases h z with ⟨C, hC⟩ | ⟨h4, h5⟩
    · exact
        ((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval (f :=
              fun _ : ℝ => C)).congr
          fun y' hy' => (hC _ (h3 y' hy')).symm
    · exact
        (hg.comp_absolutelyContinuousOnInterval (hx z hz h5 (by linarith))).congr
          fun y' hy' => (hu _ (h4 (h3 y' hy')).1).symm
  · have hB :
      ∀ᵐ w : ℂ,
        ∀ z ∈ S, MQc (ball z (ε z)) Z H → w ∈ ball z (ε z) → DifferentiableAt ℝ Z w :=
      (ae_ball_iff hS).2 fun z _ =>
        by
        by_cases hq : MQc (ball z (ε z)) Z H
        · filter_upwards [hq.ae_diff] with w hw _ using hw
        · exact Eventually.of_forall fun x h1 => absurd h1 hq
    have hB' :
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        ∀ z ∈ S,
          MQc (ball z (ε z)) Z H →
            (p.1 + p.2 * I : ℂ) ∈ ball z (ε z) → DifferentiableAt ℝ Z (p.1 + p.2 * I) :=
      vert_mp.quasiMeasurePreserving.ae hB
    filter_upwards [Measure.ae_ae_of_ae_prod hB'] with x hx
    filter_upwards [hx] with y hy
    obtain ⟨z, hz, h1, h2⟩ := hmem x y
    have hεz := hε z
    have h3 := hin x y z (by linarith) (by linarith)
    have hlc : ∀ᶠ y' : ℝ in 𝓝 y, (x + y' * I : ℂ) ∈ ball z (ε z) :=
      (Continuous.tendsto (f := fun s : ℝ => (x + s * I : ℂ)) (by fun_prop) y).eventually
        (isOpen_ball.mem_nhds h3)
    rcases h z with ⟨C, hC⟩ | ⟨h4, h5⟩
    · have : (fun y : ℝ => u (x + y * I)) =ᶠ[𝓝 y] fun _ => C := by
        filter_upwards [hlc] with y' hy' using hC _ hy'
      rw [this.deriv_eq, deriv_const, abs_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · have hd := hy z hz h5 h3
      rw [indicator_of_mem
          (show (x + y * I : ℂ) ∈ {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} from
            ⟨h4 h3, hd⟩)]
      have e : (fun y : ℝ => u (x + y * I)) =ᶠ[𝓝 y] fun y => g (Z (x + y * I)) := by
        filter_upwards [hlc] with y' hy' using hu _ (h4 hy').1
      rw [e.deriv_eq]
      have h6 : HasDerivAt (fun y : ℝ => (x + y * I : ℂ)) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
      refine
        (lip_deriv hg (hd.hasFDerivAt.comp_hasDerivAt y h6)).trans
          (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L))
      simpa using (fderiv ℝ Z (x + y * I)).le_opNorm I

lemma ring_meas (hV : IsOpen V) (hZ : ContinuousOn Z (closure V)) (hO : IsOpen O)
    (hK : IsClosed K) :
    MeasurableSet {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} :=
  ((hZ.mono subset_closure).isOpen_inter_preimage hV (hO.sdiff hK)).measurableSet.inter
    (measurableSet_of_differentiableAt ℝ Z)

/-- the energy -/
lemma u_energy (hV : IsOpen V) (hZ : ContinuousOn Z (closure V)) (hO : IsOpen O)
    (hK : IsClosed K) (hH : 0 ≤ H)
    (hqc : ∀ z ∈ V, Z z ∈ O → Z z ∉ K → ∃ ε > 0, MQc (ball z ε) Z H) {N : ℕ}
    (hN : ∀ y ∈ O, y ∉ K → {z ∈ V | Z z = y}.encard ≤ N) (L : ℝ≥0) :
    ∫⁻ z,
        ENNReal.ofReal
          ({z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z}.indicator
              (fun z => L * ‖fderiv ℝ Z z‖) z ^
            2) ≤
      ENNReal.ofReal (L ^ 2 * H) * (N * volume O) :=
  by
  set A := {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} with hA
  have hAm : MeasurableSet A := ring_meas hV hZ hO hK
  have h1 :=
    area_le hAm (F := Z) (F' := fderiv ℝ Z) (fun z hz => hz.2.hasFDerivAt)
      (fun z hz => by
        obtain ⟨ε, hε, h⟩ := hqc z hz.1.1 hz.1.2.1 hz.1.2.2
        exact ⟨_, ball_mem_nhds z hε, h.inj⟩)
      (N := N)
      (fun y => by
        by_cases hy : y ∈ O ∧ y ∉ K
        · exact
            (encard_le_encard (s := {z ∈ A | Z z = y}) (t := {z ∈ V | Z z = y}) fun z hz =>
                  ⟨hz.1.1.1, hz.2⟩).trans
              (hN y hy.1 hy.2)
        · have : {z ∈ A | Z z = y} = ∅ :=
            eq_empty_of_forall_notMem fun z hz =>
              hy (by have := hz.1.1.2; rwa [mem_preimage, hz.2] at this)
          rw [this]; simp)
      (g := O.indicator 1) (measurable_one.indicator hO.measurableSet)
  rw [lintegral_indicator_one hO.measurableSet] at h1
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hAm]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ A
  · obtain ⟨ε, hε, h⟩ := hqc z hz.1.1 hz.1.2.1 hz.1.2.2
    have h2 := BersR.sq_norm_le_det h (mem_ball_self hε) hz.2
    simp only [indicator_of_mem hz]
    rw [indicator_of_mem (show Z z ∈ O from hz.1.2.1), Pi.one_apply, mul_one, ←
      ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · simp only [indicator_of_notMem hz]; simp

end one

/-! ## 3. The sum -/

/-- the theorem for a continuum that is not on a vertical line -/
theorem ring_sum₀ {F : Set ℂ} (hF : IsPreconnected F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F)
    (hab : a.re < b.re) {S : Set ℕ} {N : ℕ → ℕ} {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    {O K : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hK : IsCompact K)
    (hKO : K ⊆ O) {V : ℕ → Set ℂ} {Z : ℕ → ℂ → ℂ} (hV : ∀ k ∈ S, IsOpen (V k))
    (hVR : ∀ k ∈ S, V k ⊆ ball 0 R) (hZ : ∀ k ∈ S, ContinuousOn (Z k) (closure (V k)))
    (hfr : ∀ k ∈ S, ∀ z ∈ frontier (V k), Z k z ∉ O)
    (hFV : ∀ k ∈ S, ∀ z ∈ F, z ∈ V k ∧ Z k z ∈ K)
    (hqc : ∀ k ∈ S, ∀ z ∈ V k, Z k z ∈ O → Z k z ∉ K → ∃ ε > 0, MQc (ball z ε) (Z k) H)
    (hN : ∀ k ∈ S, ∀ y ∈ O, y ∉ K → {z ∈ V k | Z k z = y}.encard ≤ N k)
    (hdis : ∀ k ∈ S, ∀ k' ∈ S, k < k' → ∀ z ∈ V k', Z k z ∈ K) :
    Summable fun k : S => (1 : ℝ) / N k := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨k₀, hk₀⟩
  · subst hS; exact summable_empty
  obtain ⟨g, L, hg, h1, h0⟩ := cutoff' hK ⟨_, (hFV k₀ hk₀ a ha).2⟩ hO hKO
  have hloc := fun k hk =>
    local_form (hV k hk) (hZ k hk) (hfr k hk) (hqc k hk) h1 h0 hO hK.isClosed
  have hlin := fun k hk =>
    u_lines (u := (V k).indicator fun z => g (Z k z)) (Z := Z k) (V := V k) (O := O) (K :=
      K) (H := H) hg (fun w hw => indicator_of_mem hw _) (hloc k hk) hR
  have hAK :
    ∀ k ∈ S,
      ∀ k' ∈ S,
        k < k' →
          ∀ z,
            z ∈ V k' → z ∉ {z | z ∈ V k ∩ Z k ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z k) z} :=
    fun k hk k' hk' hlt z hz h => h.1.2.2 (hdis k hk k' hk' hlt z hz)
  refine
    cap_sum (R := R) hF ha hb hab hR (C := L ^ 2 * H * (volume O).toReal) (by positivity)
      (u := fun k => (V k).indicator fun z => g (Z k z)) (v := fun k =>
      {z | z ∈ V k ∩ Z k ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z k) z}.indicator fun z =>
        L * ‖fderiv ℝ (Z k) z‖)
      (fun k hk =>
        u_cont (Z := Z k) (V := V k) (O := O) (K := K) (H := H) hg
          (fun w hw => indicator_of_mem hw _) (hloc k hk))
      (fun k hk z hz => ?_) (fun k hk z hz => ?_) (fun k hk => (hlin k hk).1)
      (fun k hk => ?_) (fun k hk => (hlin k hk).2) (fun k hk k' hk' hne z => ?_)
      (fun k hk => ?_)
  · obtain ⟨h2, h3⟩ := hFV k hk z hz
    simp only [indicator_of_mem h2]; exact (h1 _ h3).self_of_nhds.ge
  · exact
      indicator_of_notMem
        (fun h2 => absurd (mem_ball_zero_iff.1 (hVR k hk h2)) (not_lt.2 hz)) _
  · exact
      ((measurable_fderiv ℝ (Z k)).norm.const_mul _).indicator
        (ring_meas (hV k hk) (hZ k hk) hO hK.isClosed)
  · have key :
      ∀ k ∈ S,
        ∀ k' ∈ S,
          k < k' →
            {z | z ∈ V k ∩ Z k ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z k) z}.indicator
                  (fun z => (L : ℝ) * ‖fderiv ℝ (Z k) z‖) z =
                0 ∨
              {z | z ∈ V k' ∩ Z k' ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z k') z}.indicator
                  (fun z => (L : ℝ) * ‖fderiv ℝ (Z k') z‖) z =
                0 :=
      fun k hk k' hk' hlt => by
      by_cases h2 : z ∈ V k'
      · exact Or.inl (indicator_of_notMem (hAK k hk k' hk' hlt z h2) _)
      · exact
          Or.inr
            (indicator_of_notMem
              (fun h :
                  z ∈ {z | z ∈ V k' ∩ Z k' ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z k') z} =>
                h2 h.1.1)
              _)
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact key k hk k' hk' h2
    · exact (key k' hk' k hk h2).symm
  · refine
      (u_energy (hV k hk) (hZ k hk) hO hK.isClosed hH (hqc k hk) (hN k hk) L).trans
        (le_of_eq ?_)
    rw [mul_assoc (_ * _ : ℝ), ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) ^ 2 * H by positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hOb.measure_lt_top.ne,
      ENNReal.ofReal_natCast, mul_comm (volume _)]

/-- **Divergent sums of capacities.** -/
theorem ring_sum {F : Set ℂ} (hF : IsPreconnected F) {S : Set ℕ} {N : ℕ → ℕ} {R H : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) {O K : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (hK : IsCompact K) (hKO : K ⊆ O) {V : ℕ → Set ℂ} {Z : ℕ → ℂ → ℂ} (hV : ∀ k ∈ S, IsOpen (V k))
        (hVR : ∀ k ∈ S, V k ⊆ ball 0 R) (hZ : ∀ k ∈ S, ContinuousOn (Z k) (closure (V k)))
        (hfr : ∀ k ∈ S, ∀ z ∈ frontier (V k), Z k z ∉ O)
    (hFV : ∀ k ∈ S, ∀ z ∈ F, z ∈ V k ∧ Z k z ∈ K) (hqc : ∀ k ∈ S, ∀ z ∈ V k, Z k z ∈ O → Z k z ∉ K
        → ∃ ε > 0, MQc (ball z ε) (Z k) H) (hN : ∀ k ∈ S, ∀ y ∈ O, y ∉ K → {z ∈ V k | Z k z =
        y}.encard ≤ N k)
    (hdis : ∀ k ∈ S, ∀ k' ∈ S, k < k' → ∀ z ∈ V k', Z k z ∈ K) (hdiv : ¬ Summable fun k : S => (1
        : ℝ) / N k) : F.Subsingleton := by
  intro x hx c hc
  by_contra hne
  -- a rotation that makes `x`, `c` differ in the real part
  obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℂ, ‖σ‖ = 1 ∧ (σ⁻¹ * x).re < (σ⁻¹ * c).re := by
    have h1 : 0 < ‖c - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have h1' : ((‖c - x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    refine ⟨(c - x) / ‖c - x‖, by rw [norm_div, norm_real, norm_norm, div_self h1.ne'], ?_⟩
    have h2 : ((c - x) / ‖c - x‖)⁻¹ * c - ((c - x) / ‖c - x‖)⁻¹ * x = ((‖c - x‖ : ℝ) : ℂ) := by
      have := sub_ne_zero.2 (Ne.symm hne)
      field_simp
    have h3 := congrArg re h2
    rw [sub_re, ofReal_re] at h3; linarith
  have hσ0 : σ ≠ 0 := fun h => by rw [h, norm_zero] at hσ; exact zero_ne_one hσ
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ σ hσ0
  have he : ∀ z, e z = σ * z := fun z => rfl
  have hd : ∀ z w, dist (e z) (e w) = dist z w := fun z w => by rw [he, he, dist_eq_norm,
      dist_eq_norm, ← mul_sub, norm_mul, hσ, one_mul]
  have hes : ∀ z, e (σ⁻¹ * z) = z := fun z => mul_inv_cancel_left₀ hσ0 z
  have hFe : ∀ z ∈ (fun z => σ⁻¹ * z) '' F, e z ∈ F := by rintro _ ⟨z, hz, rfl⟩; rw [hes]; exact hz
  refine hdiv (ring_sum₀ (hF.image (fun z => σ⁻¹ * z) (by fun_prop)) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hc) hre hR hH hO hOb hK hKO (V := fun k => e ⁻¹' V k) (Z :=
      fun k z => Z k (e z))
    (fun k hk => (hV k hk).preimage e.continuous) (fun k hk z hz => ?_) (fun k hk => ?_)
        (fun k hk z hz => ?_) (fun k hk z hz => hFV k hk _ (hFe z hz)) (fun k hk z hz h1 h2 => ?_)
        (fun k hk y hy hy' => ?_) (fun k hk k' hk' h z hz => hdis k hk k' hk' h _ hz))
  · have := hVR k hk hz
    rw [mem_ball_zero_iff, he, norm_mul, hσ, one_mul] at this; exact mem_ball_zero_iff.2 this
  · rw [← e.preimage_closure]; exact (hZ k hk).comp e.continuous.continuousOn fun _ h => h
  · rw [← e.preimage_frontier] at hz; exact hfr k hk _ hz
  · obtain ⟨ε, hε, hq⟩ := hqc k hk _ hz h1 h2
    have hb : ∀ {w}, w ∈ ball z ε → e w ∈ ball (e z) ε := fun {w}
        hw => by rw [mem_ball, hd]; exact hw
    exact ⟨ε, hε, isOpen_ball, hq.cont.comp e.continuous.continuousOn fun _ hw => hb hw,
        fun w hw w' hw' h => e.injective (hq.inj (hb hw) (hb hw') h),
      fun w hw => (hq.met _ (hb hw)).mono fun r hr a b ha hb => hr _ _ (by rw [hd]; exact ha)
          (by rw [hd]; exact hb)⟩
  · refine le_trans ?_ (hN k hk y hy hy')
    rw [← e.injective.injOn.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨hz, hz'⟩

end MLC.Yoc
