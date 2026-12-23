/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.ChartEstimate
import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.ChartEstimate
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity

/-!
# From the smooth fractional estimate to Sobolev traces

Use a finite chart cover and a far-field estimate for smooth functions,
then pass to the trace of a Sobolev function by density and Fatou.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

theorem DT8_lipPair_mono {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A B : ℝ≥0} (h : LipPair Ψ A A) (hAB : A ≤ B) : LipPair Ψ B B := by
  refine ⟨fun x hx y hy => (h.1 x hx y hy).trans ?_, fun x hx y hy => (h.2 x hx y hy).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) (PLaplace.len_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) (PLaplace.len_nonneg _)

theorem DT8_K_meas {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (DT8_K n p f)) := by
  change Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => DT8_K n p f q.1 q.2
  unfold DT8_K
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const ?_
  refine ENNReal.measurable_ofReal.comp ?_
  exact ((continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const p).div
    ((PLaplace.continuous_len.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)

/-- The surface measure of a bounded Lipschitz domain is finite. -/
theorem DT8_finite {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
  have hDfin : volume (DT8_face k : Set (Fin k → ℝ)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_)
      (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).measure_lt_top
    simp only [DT8_face, cubeFace, openBox, TopologicalSpace.Opens.coe_mk]
    exact Set.pi_mono fun _ _ => Ioo_subset_Icc_self
  have hT : ∀ j, surfaceMeasure Ω (Ψ j).target < ⊤ := by
    intro j
    obtain ⟨hsrc, hlip, -, hface, -⟩ := hΨ j
    obtain ⟨g', hg'm, -, hle⟩ := surfaceMeasure_restrict_le_map Ω (Ψ j) A hsrc hlip hface
    have h := hle Set.univ
    rw [Measure.restrict_apply_univ, smul_apply, Measure.map_apply hg'm MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul] at h
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hDfin)
  refine ⟨?_⟩
  have hU : MeasurableSet (⋃ j, (Ψ j).target) :=
    MeasurableSet.iUnion fun j => (Ψ j).open_target.measurableSet
  calc surfaceMeasure Ω Set.univ ≤ surfaceMeasure Ω (⋃ j, (Ψ j).target) := by
        rw [surfaceMeasure, Measure.restrict_apply MeasurableSet.univ,
          Measure.restrict_apply hU, Set.univ_inter, Set.inter_eq_right.2 hcov]
    _ ≤ ∑ j, surfaceMeasure Ω (Ψ j).target := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.2 fun j _ => hT j

/-- The Slobodeckij integral of a smooth function, controlled by its boundary `Lᵖ` norm and the
`Lᵖ` norm of its derivative on `Ω`. -/
theorem DT8_smooth {k : ℕ} (hk : 1 ≤ k) (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p φ x y ∂surfaceMeasure Ω ∂surfaceMeasure Ω ≤
        C * (∫⁻ x, ‖φ x‖ₑ ^ p ∂surfaceMeasure Ω +
          ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hfinσ := DT8_finite Ω hb hΩ
  set σ := surfaceMeasure Ω with hσ
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
  set A1 : ℝ≥0 := A + 1 with hA1
  have hA1pos : (0 : ℝ) < A1 := by
    have : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    rw [hA1, NNReal.coe_add, NNReal.coe_one]; linarith
  have hcpt : IsCompact (frontier (Ω : Set (Fin (k + 1) → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  obtain ⟨δL, hδL, hleb⟩ := lebesgue_number_lemma_of_metric hcpt
    (fun j => (Ψ j).open_target) hcov
  set δ : ℝ := min δL (1 / (4 * A1)) with hδ
  have hδ0 : 0 < δ := lt_min hδL (by positivity)
  have hAδ : (A1 : ℝ) * δ ≤ 1 / 4 := by
    calc (A1 : ℝ) * δ ≤ A1 * (1 / (4 * A1)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          hA1pos.le
      _ = 1 / 4 := by field_simp
  have hcn : ∀ j, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ → ∫⁻ x in (Ψ j).target, ∫⁻ y in (Ψ j).target,
          (if len (x - y) < δ then DT8_K (k + 1) p φ x y else 0) ∂σ ∂σ ≤
        C * ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p := by
    intro j
    obtain ⟨hsrc, hlip, hup, hface, -⟩ := hΨ j
    exact DT8_chart_near hk hp Ω (Ψ j) A1 hsrc
      (DT8_lipPair_mono hlip (by rw [hA1]; exact le_add_of_nonneg_right zero_le_one))
      hup hface hAδ
  choose Cj hCj hCjb using hcn
  set q : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + (p - 1) with hq
  have hq0 : 0 < q := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hq]; push_cast; linarith
  set cfar : ℝ≥0∞ := ENNReal.ofReal (δ ^ (-q)) * 2 ^ (p - 1) with hcfar
  have hcfar_ne : cfar ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  have hσt : σ Set.univ ≠ ⊤ := measure_ne_top σ _
  refine ⟨∑ j, Cj j + cfar * (σ Set.univ + σ Set.univ), ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun j _ => hCj j, ENNReal.mul_ne_top hcfar_ne
      (ENNReal.add_ne_top.2 ⟨hσt, hσt⟩)⟩, fun φ hφ hφc => ?_⟩
  have hφm : Measurable φ := hφ.continuous.measurable
  have hKm := DT8_K_meas (n := k + 1) (p := p) hφm
  set N : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
    fun x y => if len (x - y) < δ then DT8_K (k + 1) p φ x y else 0 with hN
  set F : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
    fun x y => if len (x - y) < δ then 0 else DT8_K (k + 1) p φ x y with hF
  have hLm : MeasurableSet {q : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | len (q.1 - q.2) < δ} :=
    measurableSet_lt (PLaplace.continuous_len.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const
  have hNm : Measurable (Function.uncurry N) := Measurable.ite hLm hKm measurable_const
  have hFm : Measurable (Function.uncurry F) := Measurable.ite hLm measurable_const hKm
  have hNF : ∀ x y, DT8_K (k + 1) p φ x y = N x y + F x y := by
    intro x y
    simp only [hN, hF]
    split_ifs <;> simp
  -- the near part for a boundary point
  have hnear : ∀ x ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)), ∫⁻ y, N x y ∂σ ≤
      ∑ j, (Ψ j).target.indicator (fun x => ∫⁻ y in (Ψ j).target, N x y ∂σ) x := by
    intro x hx
    obtain ⟨j, hj⟩ := hleb x hx
    have hxj : x ∈ (Ψ j).target := hj (Metric.mem_ball_self hδL)
    have heq : ∫⁻ y, N x y ∂σ = ∫⁻ y in (Ψ j).target, N x y ∂σ := by
      rw [← lintegral_indicator (Ψ j).open_target.measurableSet]
      congr 1
      funext y
      by_cases hy : y ∈ (Ψ j).target
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp only [hN]
        have : ¬ len (x - y) < δ := by
          intro h
          apply hy
          apply hj
          rw [Metric.mem_ball, dist_eq_norm, ← len_sub_comm] at *
          exact lt_of_le_of_lt (PLaplace.norm_le_len _) (lt_of_lt_of_le h (min_le_left _ _))
        simp only [this, ↓reduceIte]
    rw [heq]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
      (Ψ j).target.indicator (fun x => ∫⁻ y in (Ψ j).target, N x y ∂σ) x)
      (fun _ _ => by positivity) (Finset.mem_univ j))
    rw [Set.indicator_of_mem hxj]
  -- the far part
  have hfar : ∀ x y, F x y ≤ cfar * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) := by
    intro x y
    simp only [hF]
    split_ifs with h1
    · positivity
    unfold DT8_K
    split_ifs with h2
    · positivity
    have hL : δ ≤ len (x - y) := not_lt.1 h1
    have hLpos : 0 < len (x - y) := lt_of_lt_of_le hδ0 hL
    rw [DT8_ofReal_div hp0 hLpos]
    have hΔ : ‖φ x - φ y‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) :=
      calc ‖φ x - φ y‖ₑ ^ p ≤ (‖φ x‖ₑ + ‖φ y‖ₑ) ^ p := by gcongr; exact eNorm_sub_le
        _ ≤ 2 ^ (p - 1) * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le
    calc ‖φ x - φ y‖ₑ ^ p * ENNReal.ofReal (len (x - y) ^ (-q))
        ≤ 2 ^ (p - 1) * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) * ENNReal.ofReal (δ ^ (-q)) :=
          mul_le_mul' hΔ (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hδ0 hL (by linarith)))
      _ = cfar * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) := by rw [hcfar]; ring
  have hNm1 : ∀ x, Measurable (N x) := fun x => hNm.comp (measurable_const.prodMk measurable_id)
  have hInner : ∀ x ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)), ∫⁻ y, DT8_K (k + 1) p φ x y ∂σ ≤
      ∑ j, (Ψ j).target.indicator (fun x => ∫⁻ y in (Ψ j).target, N x y ∂σ) x +
        ∫⁻ y, F x y ∂σ := by
    intro x hx
    simp_rw [hNF x]
    rw [lintegral_add_left (hNm1 x)]
    exact add_le_add_left (hnear x hx) _
  have hae : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [hσ, surfaceMeasure]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hIndm : ∀ j, Measurable ((Ψ j).target.indicator
      (fun x => ∫⁻ y in (Ψ j).target, N x y ∂σ)) := fun j =>
    hNm.lintegral_prod_right'.indicator (Ψ j).open_target.measurableSet
  have hφp : Measurable fun y => ‖φ y‖ₑ ^ p := hφm.eNorm.pow_const p
  have hfarI : ∫⁻ x, ∫⁻ y, cfar * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) ∂σ ∂σ =
      cfar * ((∫⁻ x, ‖φ x‖ₑ ^ p ∂σ) * σ Set.univ + (∫⁻ x, ‖φ x‖ₑ ^ p ∂σ) * σ Set.univ) := by
    have e1 : ∀ x, ∫⁻ y, cfar * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) ∂σ =
        cfar * (‖φ x‖ₑ ^ p * σ Set.univ + ∫⁻ y, ‖φ y‖ₑ ^ p ∂σ) := fun x => by
      rw [lintegral_const_mul' _ _ hcfar_ne, lintegral_add_left measurable_const, lintegral_const]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ hcfar_ne, lintegral_add_left (hφp.mul_const _),
      lintegral_mul_const _ hφp, lintegral_const]
  set Iv := ∫⁻ x, ‖φ x‖ₑ ^ p ∂σ with hIv
  set Ig := ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ p with hIg
  calc ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p φ x y ∂σ ∂σ
      ≤ ∫⁻ x, (∑ j, (Ψ j).target.indicator (fun x => ∫⁻ y in (Ψ j).target, N x y ∂σ) x +
          ∫⁻ y, F x y ∂σ) ∂σ := lintegral_mono_ae (hae.mono fun x hx => hInner x hx)
    _ = ∑ j, ∫⁻ x in (Ψ j).target, ∫⁻ y in (Ψ j).target, N x y ∂σ ∂σ +
          ∫⁻ x, ∫⁻ y, F x y ∂σ ∂σ := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => hIndm j),
          lintegral_finsetSum _ fun j _ => hIndm j]
        congr 1
        exact Finset.sum_congr rfl fun j _ => lintegral_indicator (Ψ j).open_target.measurableSet _
    _ ≤ ∑ j, Cj j * Ig + ∫⁻ x, ∫⁻ y, cfar * (‖φ x‖ₑ ^ p + ‖φ y‖ₑ ^ p) ∂σ ∂σ :=
        add_le_add (Finset.sum_le_sum fun j _ => hCjb j φ hφ hφc)
          (lintegral_mono fun x => lintegral_mono fun y => hfar x y)
    _ = (∑ j, Cj j) * Ig + cfar * (σ Set.univ + σ Set.univ) * Iv := by
        rw [hfarI, Finset.sum_mul]; ring
    _ ≤ (∑ j, Cj j) * Ig + cfar * (σ Set.univ + σ Set.univ) * Iv +
          ((∑ j, Cj j) * Iv + cfar * (σ Set.univ + σ Set.univ) * Ig) := le_self_add
    _ = _ := by ring

/-- The operator norm of a linear functional on `Fin n → ℝ` is at most the sum of the absolute
values on the coordinate vectors. -/
theorem DT8_opNorm_le {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  calc ‖L v‖ = ‖∑ i, v i * L (Pi.single i 1)‖ := by
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ i, ‖v i * L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, |L (Pi.single i 1)| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Real.norm_eq_abs (L _), mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |L (Pi.single i 1)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem DT8_K_congr {n : ℕ} {p : ℝ} {μ : Measure (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (h : f =ᵐ[μ] g) :
    ∫⁻ x, ∫⁻ y, DT8_K n p f x y ∂μ ∂μ = ∫⁻ x, ∫⁻ y, DT8_K n p g x y ∂μ ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  unfold DT8_K
  rw [hx, hy]

/-- The boundary part of the smooth bound. -/
theorem DT8_val_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp0 : 0 < p) (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (w : SobolevSpace Ω p) {ψ : (Fin n → ℝ) → ℝ} (h : T w =ᵐ[surfaceMeasure Ω] ψ) :
    ∫⁻ x, ‖ψ x‖ₑ ^ p ∂surfaceMeasure Ω ≤ ENNReal.ofReal (‖T‖ * ‖w‖) ^ p := by
  have e : ∫⁻ x, ‖ψ x‖ₑ ^ p ∂surfaceMeasure Ω = ∫⁻ x, ‖T w x‖ₑ ^ p ∂surfaceMeasure Ω :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [e, lintegral_enorm_rpow_eq hp0]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (T.le_opNorm w)) hp0.le

/-- The gradient part of the smooth bound. -/
theorem DT8_grad_bound {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp0 : 0 < p) (w : SobolevSpace Ω p) {ψ : (Fin (k + 1) → ℝ) → ℝ}
    (hgrad : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))]
      (fun x i => fderiv ℝ ψ x (Pi.single i 1))) :
    ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ ψ x‖ₑ ^ p ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ‖w‖) ^ p := by
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
      ‖fderiv ℝ ψ x‖ₑ ^ p ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ p * ‖w.grad x‖ₑ ^ p := by
    filter_upwards [hgrad] with x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((DT8_opNorm_le _).trans ?_)
    calc ∑ i, |fderiv ℝ ψ x (Pi.single i 1)| ≤ ∑ _i : Fin (k + 1), ‖w.grad x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := congrFun hx i
          rw [← this, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le _ i
      _ = ((k + 1 : ℕ) : ℝ) * ‖w.grad x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  calc ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ ψ x‖ₑ ^ p
      ≤ ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)),
          ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ p * ‖w.grad x‖ₑ ^ p := lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ p * ENNReal.ofReal ‖w.grad‖ ^ p := by
        rw [lintegral_const_mul' _ _ hc, lintegral_enorm_rpow_eq hp0]
    _ ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ p * ENNReal.ofReal ‖w‖ ^ p :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ _)) hp0.le)
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- Fatou's lemma for the double integral of the kernel along an a.e. convergent sequence. -/
theorem DT8_fatou {n : ℕ} {p : ℝ} (hp0 : 0 < p) {μ : Measure (Fin n → ℝ)} [SFinite μ]
    {f : ℕ → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ} (hf : ∀ m, Measurable (f m))
    (h : ∀ᵐ x ∂μ, Tendsto (fun m => f m x) atTop (𝓝 (g x))) :
    ∫⁻ x, ∫⁻ y, DT8_K n p g x y ∂μ ∂μ ≤
      liminf (fun m => ∫⁻ x, ∫⁻ y, DT8_K n p (f m) x y ∂μ ∂μ) atTop := by
  have hSm : ∀ m, Measurable (Function.uncurry (DT8_K n p (f m))) := fun m => DT8_K_meas (hf m)
  have hpt : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, DT8_K n p g x y ≤
      liminf (fun m => DT8_K n p (f m) x y) atTop := by
    filter_upwards [h] with x hx
    filter_upwards [h] with y hy
    unfold DT8_K
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; positivity
    simp only [hxy, ↓reduceIte]
    refine le_of_eq (Tendsto.liminf_eq ?_).symm
    exact ENNReal.tendsto_ofReal (((hx.sub hy).abs.rpow_const (Or.inr hp0.le)).div_const _)
  calc ∫⁻ x, ∫⁻ y, DT8_K n p g x y ∂μ ∂μ
      ≤ ∫⁻ x, liminf (fun m => ∫⁻ y, DT8_K n p (f m) x y ∂μ) atTop ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with x hx
        exact (lintegral_mono_ae hx).trans (lintegral_liminf_le' fun m =>
          ((hSm m).comp (measurable_const.prodMk measurable_id)).aemeasurable)
    _ ≤ _ := lintegral_liminf_le' fun m => (hSm m).lintegral_prod_right'.aemeasurable

/-- The target, for `n = k + 1`: smooth approximation, the uniform smooth bound, an a.e.
convergent subsequence of the traces, and Fatou's lemma. -/
theorem DT8_main {k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ k + 1)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ p T) (G : SobolevSpace Ω p) :
    ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p (T G) x y ∂surfaceMeasure Ω ∂surfaceMeasure Ω < ⊤ := by
  have hp0 : 0 < p := by linarith
  have hfinσ := DT8_finite Ω hb hΩ
  obtain ⟨C, hC, hbound⟩ := DT8_smooth hk Ω hb hΩ hp
  obtain ⟨φ, _wExt, _s, t, hφ, -, -, ht, -⟩ := exists_ambient_smooth_approx Ω hb hΩ p G
  have hTt : Tendsto (fun j => T (t j)) atTop (𝓝 (T G)) := (T.continuous.tendsto G).comp ht
  obtain ⟨ns, hns_mono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hTt).exists_seq_tendsto_ae
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖G‖ + 1 := ⟨_, rfl⟩
  have hev : ∀ᶠ j in atTop, ‖t j‖ ≤ M :=
    (ht.norm.eventually (gt_mem_nhds (hM ▸ lt_add_one ‖G‖))).mono fun j hj => hj.le
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = C * (ENNReal.ofReal (‖T‖ * M) ^ p +
    ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * M) ^ p) := ⟨_, rfl⟩
  have hBt : B ≠ ⊤ := hB ▸ ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top,
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top⟩)
  have hBj : ∀ j, ‖t j‖ ≤ M → ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p (T (t j)) x y
      ∂surfaceMeasure Ω ∂surfaceMeasure Ω ≤ B := by
    intro j hj
    obtain ⟨hφs, hφcs, -, -, hval, hgrad⟩ := hφ j
    have hφ1 : ContDiff ℝ 1 (φ j) := hφs.of_le (by exact_mod_cast le_top)
    have hTφ : T (t j) =ᵐ[surfaceMeasure Ω] φ j :=
      hT (t j) (φ j) hφs.continuous.continuousOn hval
    rw [DT8_K_congr hTφ, hB]
    refine (hbound (φ j) hφ1 hφcs).trans (mul_le_mul' le_rfl (add_le_add ?_ ?_))
    · refine (DT8_val_bound hp0 T (t j) hTφ).trans ?_
      gcongr
    · refine (DT8_grad_bound hp0 (t j) hgrad).trans ?_
      gcongr
  have hns_top : Tendsto ns atTop atTop := hns_mono.tendsto_atTop
  calc ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p (T G) x y ∂surfaceMeasure Ω ∂surfaceMeasure Ω
      ≤ liminf (fun m => ∫⁻ x, ∫⁻ y, DT8_K (k + 1) p (T (t (ns m))) x y
          ∂surfaceMeasure Ω ∂surfaceMeasure Ω) atTop :=
        DT8_fatou (f := fun m => ⇑(T (t (ns m)))) (g := ⇑(T G)) hp0
          (fun m => (Lp.stronglyMeasurable _).measurable) hns
    _ ≤ B := liminf_le_of_frequently_le'
        ((hns_top.eventually hev).mono fun m hm => hBj (ns m) hm).frequently
    _ < ⊤ := lt_top_iff_ne_top.2 hBt

end PLaplace
