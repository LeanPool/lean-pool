/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.Coboundary
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.Maximal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Pointwise -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem orbitAverage_congr_ae (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (hfg : f =ᵐ[μ] g) :
    ∀ᵐ ω ∂μ, ∀ n, orbitAverage T f n ω = orbitAverage T g n ω := by
  exact ae_all_iff.mpr fun n =>
    hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hfg (n + 1)

omit [MeasurableSpace Ω] in
private theorem abs_orbitAverage_sub_le (T : Ω → Ω) (f g : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    |orbitAverage T f n ω - orbitAverage T g n ω| ≤
      orbitAverage T (fun x => |f x - g x|) n ω := by
  simp only [orbitAverage, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem exists_clipped_approximation [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hm : Measurable f) (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Ω → ℝ, Measurable b ∧ Integrable b μ ∧
      (∃ C : ℝ, ∀ ω, |b ω| ≤ C) ∧
      Integrable (fun ω => |f ω - b ω|) μ ∧ (∫ ω, |f ω - b ω| ∂μ) < ε := by
  -- Clip at increasing finite levels; the clipping error is dominated by |f|.
  let b : ℕ → Ω → ℝ := fun n ω => max (-(n : ℝ)) (min (f ω) (n : ℝ))
  have hbm (n : ℕ) : Measurable (b n) :=
    measurable_const.max (hm.min measurable_const)
  have hbb (n : ℕ) (ω : Ω) : |b n ω| ≤ (n : ℝ) := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_right _ _)⟩
  have hbi (n : ℕ) : Integrable (b n) μ :=
    Integrable.of_bound (hbm n).aestronglyMeasurable n
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hbb n ω)
  have herr (n : ℕ) (ω : Ω) : |f ω - b n ω| ≤ |f ω| := by
    dsimp only [b]
    rcases le_total (f ω) (n : ℝ) with h | h
    · rw [min_eq_left h]
      rcases le_total (-(n : ℝ)) (f ω) with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith [show (0 : ℝ) ≤ n by positivity]
    · rw [min_eq_right h, max_eq_right (neg_le_self (Nat.cast_nonneg n)),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith [show (0 : ℝ) ≤ n by positivity]
  have hlim (ω : Ω) : Tendsto (fun n => |f ω - b n ω|) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge |f ω|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hfn : |f ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp only [b, min_eq_left ((le_abs_self _).trans hfn),
      max_eq_right (abs_le.mp hfn).1, sub_self, abs_zero]
  have hint : Tendsto (fun n => ∫ ω, |f ω - b n ω| ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω => |f ω|) (fun n => by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (hm.sub (hbm n)).norm.aestronglyMeasurable)
      hf.abs (fun n => Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_abs] using herr n ω)
      (Eventually.of_forall hlim)
  obtain ⟨n, hn⟩ := (hint.eventually (gt_mem_nhds hε)).exists
  exact ⟨b n, hbm n, hbi n, ⟨n, hbb n⟩, (hf.sub (hbi n)).abs, hn⟩

private theorem exists_convergent_approximation [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hm : Measurable f) (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      Integrable (fun ω => |f ω - g ω|) μ ∧
      (∫ ω, |f ω - g ω| ∂μ) < 2 * ε ∧
      Integrable (fun ω => |μ[b | MeasurableSpace.invariants T] ω -
        μ[f | MeasurableSpace.invariants T] ω|) μ ∧
      (∫ ω, |μ[b | MeasurableSpace.invariants T] ω -
        μ[f | MeasurableSpace.invariants T] ω| ∂μ) < ε ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => orbitAverage T g n ω) atTop
        (𝓝 (μ[b | MeasurableSpace.invariants T] ω)) := by
  -- Approximate the clipped input by the accepted invariant-coboundary theorem.
  obtain ⟨b, hbm, hbi, hbb, hfbi, hfb⟩ := exists_clipped_approximation f hm hf hε
  obtain ⟨g₀, hgi, _, hbg, hlim⟩ :=
    invariant_coboundary_approximation_of_measurePreserving μ T hT b hbm hbi hbb hε
  let g := hgi.aestronglyMeasurable.mk g₀
  have hgg : g₀ =ᵐ[μ] g := hgi.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hgi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgint : Integrable g μ := hgi.congr hgg
  have hbgeq : (∫ ω, |b ω - g ω| ∂μ) = ∫ ω, |b ω - g₀ ω| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hgg] with ω hω using congrArg (fun z => |b ω - z|) hω.symm
  refine ⟨b, g, hgm, hgint, (hf.sub hgint).abs, ?_,
    (integrable_condExp.sub integrable_condExp).abs, ?_, ?_⟩
  · calc
      (∫ ω, |f ω - g ω| ∂μ) ≤
          (∫ ω, |f ω - b ω| + |b ω - g ω| ∂μ) :=
        integral_mono (hf.sub hgint).abs (hfbi.add (hbi.sub hgint).abs)
          (fun ω => abs_sub_le (f ω) (b ω) (g ω))
      _ = (∫ ω, |f ω - b ω| ∂μ) + ∫ ω, |b ω - g₀ ω| ∂μ := by
        rw [integral_add (f := fun ω => |f ω - b ω|) (g := fun ω => |b ω - g ω|)
          hfbi (hbi.sub hgint).abs, hbgeq]
      _ < 2 * ε := by linarith
  · -- Conditional expectation contracts the clipping error in L¹.
    calc
      _ = ∫ ω, |μ[f - b | MeasurableSpace.invariants T] ω| ∂μ := by
        apply integral_congr_ae
        filter_upwards [condExp_sub hf hbi (MeasurableSpace.invariants T)] with ω hω
        rw [hω, Pi.sub_apply, abs_sub_comm]
      _ ≤ ∫ ω, |f ω - b ω| ∂μ := integral_abs_condExp_le (f - b)
      _ < ε := hfb
  · filter_upwards [hlim, orbitAverage_congr_ae T hT hgg] with ω hω heq
    exact hω.congr (fun n => heq n)

private theorem pointwise_birkhoff_measurable [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hm : Measurable f) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => orbitAverage T f n ω) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) := by
  classical
  -- Choose clipping and coboundary errors at the square of a geometric scale.
  let a : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  have ha (j : ℕ) : 0 < a j := pow_pos (by norm_num) j
  have happrox (j : ℕ) := exists_convergent_approximation T hT f hm hf
    (mul_pos (ha j) (ha j))
  choose b g hgm _hgi herri herr hcondi hcond hlim using happrox
  let p : ℕ → Ω → ℝ := fun j => μ[b j | MeasurableSpace.invariants T]
  let c : Ω → ℝ := μ[f | MeasurableSpace.invariants T]
  let E : ℕ → Set Ω := fun j =>
    {ω | ∃ n : ℕ, a j < orbitAverage T (fun x => |f x - g j x|) n ω}
  let D : ℕ → Set Ω := fun j => {ω | a j ≤ |p j ω - c ω|}
  -- The weak maximal inequality controls every orbit-average error at once.
  have hE (j : ℕ) : μ (E j) ≤ ENNReal.ofReal (2 * a j) := by
    have hmeas : Measurable (fun x => |f x - g j x|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hm.sub (hgm j)).norm
    apply (weak_maximal_of_measurePreserving μ T hT _ hmeas (herri j)
      (fun x => abs_nonneg _) (ha j)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (a j)⁻¹ * (2 * (a j * a j)) :=
        mul_le_mul_of_nonneg_left (herr j).le (inv_nonneg.mpr (ha j).le)
      _ = 2 * a j := by field_simp
  -- Conditional L¹ contraction and Markov's inequality control the limit errors.
  have hD (j : ℕ) : μ (D j) ≤ ENNReal.ofReal (a j) := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => abs_nonneg (p j ω - c ω)) (hcondi j) (a j)
    have hreal : μ.real (D j) ≤ a j := by
      apply (mul_le_mul_iff_right₀ (ha j)).mp
      exact hmarkov.trans (hcond j).le
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Both exceptional sequences have summable probabilities, so Borel–Cantelli applies.
  have hsum : Summable a := summable_geometric_of_norm_lt_one (by norm_num)
  have hEae := ae_eventually_notMem (μ := μ)
    (ne_top_of_le_ne_top (hsum.mul_left 2).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE))
  have hDae := ae_eventually_notMem (μ := μ)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hD))
  have hallae : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => orbitAverage T (g j) n ω)
      atTop (𝓝 (p j ω)) := ae_all_iff.mpr hlim
  filter_upwards [hEae, hDae, hallae] with ω hEω hDω hlimω
  -- First let the averaging length grow for a fixed good approximation.
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hatop : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j, hEj, hDj, hj⟩ := (hEω.and (hDω.and
    (hatop.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))))).exists
  have hmax (n : ℕ) : orbitAverage T (fun x => |f x - g j x|) n ω ≤ a j := by
    exact le_of_not_gt (fun hn => hEj ⟨n, hn⟩)
  have hce : |p j ω - c ω| < a j := lt_of_not_ge hDj
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlimω j) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  -- Finally send the geometric scale to zero in the three-term error bound.
  have hgn : |orbitAverage T (g j) n ω - p j ω| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have hfn := (abs_orbitAverage_sub_le T f (g j) n ω).trans (hmax n)
  have htriangle := (abs_sub_le (orbitAverage T f n ω)
    (orbitAverage T (g j) n ω) (c ω)).trans
      (add_le_add le_rfl (abs_sub_le (orbitAverage T (g j) n ω) (p j ω) (c ω)))
  rw [Real.dist_eq]
  linarith only [htriangle, hfn, hgn, hce, hj]

/-- Birkhoff's pointwise ergodic theorem; used for Dynkin (1978) Lemma 6.1.
For a measure-preserving map, integrable forward averages converge almost
everywhere to conditional expectation on the literal invariant field. -/
theorem pointwise_birkhoff_of_measurePreserving
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => orbitAverage T f n ω) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) := by
  -- Take a measurable representative and transport all averages on one full event.
  let f₀ := hf.aestronglyMeasurable.mk f
  have hff : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hfm : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hlim := pointwise_birkhoff_measurable T hT f₀ hfm (hf.congr hff)
  filter_upwards [hlim, orbitAverage_congr_ae T hT hff,
    condExp_congr_ae (m := MeasurableSpace.invariants T) hff] with ω hω havg hce
  rw [hce]
  exact hω.congr (fun n => (havg n).symm)

/-- The explicit positive-length Cesàro form of Birkhoff's pointwise ergodic
theorem; used for Dynkin (1978) Lemma 6.1. -/
theorem tendsto_cesaro_of_measurePreserving
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), f (T^[k] ω)) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) := by
  -- Positive-length Cesàro averages are precisely the existing orbit averages.
  exact pointwise_birkhoff_of_measurePreserving μ T hT f hf

end ErgodicTheory
