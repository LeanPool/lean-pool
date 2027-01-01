/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientConvergence
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.TruncationCompactness
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Truncations of the limit

Identify the weak limits of the truncations and their gradients, and obtain
the truncation representatives of the almost-everywhere limit.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- `T_k ∘ T_{k'} = T_k` for `k ≤ k'`. -/
theorem DE1_trunc_trunc {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hkk : k ≤ k') (t : ℝ) :
    trunc k hk (trunc k' hk' t) = trunc k hk t := by
  unfold trunc
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- For `k < k'`, `|T_{k'} t| < k ↔ |t| < k`. -/
theorem DE1_abs_trunc_lt_iff {k k' : ℝ} (hk' : 0 < k') (hkk : k < k') (t : ℝ) :
    |trunc k' hk' t| < k ↔ |t| < k := by
  by_cases h : |t| ≤ k'
  · rw [DE1_trunc_of_abs_le hk' h]
  · rw [DE1_abs_trunc_eq hk' (le_of_lt (not_le.1 h))]
    constructor
    · intro h'
      linarith
    · intro h'
      linarith [not_le.1 h]

/-- `dot` against a coordinate vector, on the left. -/
theorem DE1_single_dot {n : ℕ} (i : Fin n) (t : ℝ) (v : Fin n → ℝ) :
    dot (Pi.single i t) v = t * v i := by
  rw [show dot (Pi.single i t) v = dot v (Pi.single i t) by
    unfold dot
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _, dot_single_right, mul_comm]

private theorem DE1_integral_indicator_test {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (f : X → ℝ) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x * f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- A coordinate is bounded by the length. -/
private theorem DE1_abs_apply_le_len {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : |c i| ≤ len c := by
  rw [← norm_ofLp_eq_len, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 c) i

section DE1LimitTruncOfNull

variable {n : ℕ} (hn : 1 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {w : ℕ → SobolevSpace Ω p} {k : ℝ} (hk : 0 < k) {C : ℝ}
    (hC : ∀ j, ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).grad x) atTop (𝓝 (G x)))

include hn hΩ hp hk hC hu hG

/-- Step 4, truncations of the limit at a level `k` with `|{|u| = k}| = 0`: if `w_j → u` and
`Dw_j → G` a.e. and the truncations `T_k w_j ∈ W^{1,p}_0(Ω)` satisfy `‖D T_k w_j‖ₚ^p ≤ C k`, then
`T_k u ∈ W^{1,p}_0(Ω)` with gradient `1_{|u|<k} G`. The truncations are bounded in
`W^{1,p}_0(Ω)` by the zero-trace Poincaré inequality, so a subsequence converges weakly by
reflexivity; testing with indicators
identifies the weak limit, by dominated convergence for the values and by Vitali for the
gradients, which converge a.e. off `{|u| = k}`. -/
theorem DE1_limit_trunc_of_null
    (hnull : volume.restrict (Ω : Set (Fin n → ℝ)) {x | |u x| = k} = 0) :
    ∃ V : SobolevSpace Ω p, V ∈ zeroTraceSubspace Ω p ∧
      V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      ⇑V.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |u x| < k then G x else 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := hp.le
  obtain ⟨K, hK0, hK⟩ := DE1_norm_le_grad hn Ω hΩ p
  choose v hv0 hvv hvg hvb using hC
  have hC0 : 0 ≤ C := by
    have h := (Real.rpow_nonneg (norm_nonneg (v 0).grad) p).trans (hvb 0)
    by_contra hc
    nlinarith
  have hgb : ∀ j, ‖(v j).grad‖ ≤ (C * k) ^ (1 / p) := fun j => by
    calc ‖(v j).grad‖ = (‖(v j).grad‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (C * k) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hvb j) (by positivity)
  have hvn : ∀ j, ‖(⟨v j, hv0 j⟩ : zeroTraceSubspace Ω p)‖ ≤ K * (C * k) ^ (1 / p) := fun j =>
    (hK ⟨v j, hv0 j⟩).trans (mul_le_mul_of_nonneg_left (hgb j) hK0.le)
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  obtain ⟨V0, ψ, hψ, hweak⟩ := exists_weakly_convergent_subseq (reflexive_w1pZero Ω p hp)
    (fun j => (⟨v j, hv0 j⟩ : zeroTraceSubspace Ω p)) ⟨_, hvn⟩
  -- the indicator test functions
  have hind : ∀ s : Set (Fin n → ℝ), MeasurableSet s → MemLp (s.indicator fun _ => (1 : ℝ))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun s hs =>
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hsint (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) (f : (Fin n → ℝ) → ℝ) :=
    DE1_integral_indicator_test (μ := volume.restrict (Ω : Set (Fin n → ℝ))) hs f
  refine ⟨V0, V0.property, ?_, ?_⟩
  · -- the values: dominated convergence
    have hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (v (ψ j)).value x) atTop (𝓝 (trunc k hk (u x))) := by
      filter_upwards [hu, ae_all_iff.2 hvv] with x hx hxv
      simp_rw [hxv]
      exact ((continuous_trunc k hk).tendsto _).comp (hx.comp hψ.tendsto_atTop)
    have hTm : AEStronglyMeasurable (fun x => trunc k hk (u x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      aestronglyMeasurable_of_tendsto_ae _ (fun j => Lp.aestronglyMeasurable _) hlim
    have hTi : Integrable (fun x => trunc k hk (u x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      Integrable.of_bound hTm k (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_trunc_le_both k hk _).2)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => ((Lp.memLp (V0 : SobolevSpace Ω p).value).integrable
        (ENNReal.one_le_ofReal.2 hp1)).integrableOn) (fun s _ _ => hTi.integrableOn)
      fun s hs _ => ?_
    obtain ⟨ℓ, hℓ⟩ := DE1_exists_dual_value hp _ (hind s hs)
    have h1 := hweak ℓ
    have h2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        s.indicator (fun _ => (1 : ℝ)) x * (v (ψ j)).value x) atTop
        (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), s.indicator (fun _ => (1 : ℝ)) x * trunc k hk (u x)))
            := by
      refine tendsto_integral_of_dominated_convergence (fun _ => k)
        (fun j => ((measurable_const.indicator hs).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _))) (integrable_const k) (fun j => ?_) ?_
      · filter_upwards [hvv (ψ j)] with x hx
        rw [hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h3 : |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by by_cases hxs : x ∈ s <;> simp [hxs]
        have h4 := (abs_trunc_le_both k hk ((w (ψ j)).value x)).2
        calc |s.indicator (fun _ => (1 : ℝ)) x| * |trunc k hk ((w (ψ j)).value x)| ≤ 1 * k :=
              mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
          _ = k := one_mul k
      · filter_upwards [hlim] with x hx
        exact hx.const_mul _
    have h1' : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        s.indicator (fun _ => (1 : ℝ)) x * (v (ψ j)).value x) atTop
        (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
          s.indicator (fun _ => (1 : ℝ)) x * (V0 : SobolevSpace Ω p).value x)) := by
      rw [(hℓ V0).2]
      exact h1.congr fun j => ((hℓ ⟨v (ψ j), hv0 (ψ j)⟩).2).symm
    rw [← hsint s hs, ← hsint s hs]
    exact tendsto_nhds_unique h1' h2
  · -- the gradients: Vitali, componentwise
    obtain ⟨G', hG'_def⟩ : ∃ G' : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n),
        ∀ x, G' x = if |u x| < k then G x else 0 := ⟨_, fun _ => rfl⟩
    rw [show (fun x => if |u x| < k then G x else 0) = G' from funext fun x => (hG'_def x).symm]
    have hlimg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (v (ψ j)).grad x) atTop (𝓝 (G' x)) := by
      filter_upwards [hu, hG, ae_all_iff.2 hvg, measure_eq_zero_iff_ae_notMem.1 hnull]
        with x hx hxG hxv hxk
      have hx' := hx.comp hψ.tendsto_atTop
      have hxG' := hxG.comp hψ.tendsto_atTop
      have hne : |u x| ≠ k := hxk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ j in atTop, |(w (ψ j)).value x| < k :=
          ((continuous_abs.tendsto _).comp hx').eventually_lt_const hlt
        simp only [hG'_def, hlt, ↓reduceIte]
        refine hxG'.congr' ?_
        filter_upwards [hev] with j hj
        rw [hxv (ψ j)]
        simp only [hj, ↓reduceIte, Function.comp_apply]
      · have hev : ∀ᶠ j in atTop, k < |(w (ψ j)).value x| :=
          ((continuous_abs.tendsto _).comp hx').eventually_const_lt hgt
        have hnlt : ¬ |u x| < k := not_lt.2 hgt.le
        simp only [hG'_def, hnlt, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with j hj
        rw [hxv (ψ j)]
        simp only [not_lt.2 hj.le, ↓reduceIte]
    have hGm : AEStronglyMeasurable G' (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      aestronglyMeasurable_of_tendsto_ae _ (fun j => Lp.aestronglyMeasurable _) hlimg
    -- `L¹` convergence of the gradients by Vitali’s theorem
    have hvitall := (vec_vitali_below_exponent (D := (Ω : Set (Fin n → ℝ)))
      hΩm.nullMeasurableSet (by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top)
      (fun j x => WithLp.ofLp ((v (ψ j)).grad x)) (fun x => WithLp.ofLp (G' x))
      (fun j => (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (tendstoInMeasure_of_tendsto_ae
        (fun j => (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))
        (hlimg.mono fun x hx => ((PiLp.continuous_ofLp 2 _).tendsto _).comp hx))
      p hp (Real.toNNReal ((C * k) ^ (1 / p))) (fun j => ?_) 1 le_rfl hp)
    swap
    · have e : (fun x => len (WithLp.ofLp ((v (ψ j)).grad x))) = fun x => ‖(v (ψ j)).grad x‖ :=
        funext fun x => (norm_ofLp_eq_len _).symm
      rw [e, eLpNorm_norm, ← Lp.eNorm_def, ← ofReal_norm]
      all_goals first
        | exact ENNReal.ofReal_le_ofReal (hgb (ψ j))
        | exact Lp.aestronglyMeasurable _
    obtain ⟨-, ⟨-, hGl⟩, hvit⟩ := hvitall
    have hVi : Integrable (⇑(V0 : SobolevSpace Ω p).grad) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1)
    have hGi : Integrable (fun x => WithLp.ofLp (G' x)) (volume.restrict (Ω : Set (Fin n → ℝ)))
        := by
      have h := (memLp_one_iff_integrable.1 (by simpa using hGl))
      refine Integrable.mono' h ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hGm)
        (Eventually.of_forall fun x => ?_)
      exact (pi_norm_le_iff_of_nonneg (len_nonneg _)).2 fun i => by
        rw [Real.norm_eq_abs]
        exact DE1_abs_apply_le_len _ i
    have hcoord : ∀ i : Fin n, (fun x => (V0 : SobolevSpace Ω p).grad x i)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => G' x i := by
      intro i
      have hVii : Integrable (fun x => (V0 : SobolevSpace Ω p).grad x i)
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hVi
      have hGii : Integrable (fun x => G' x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).integrable_comp hGi
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hVii.integrableOn)
        (fun s _ _ => hGii.integrableOn) fun s hs _ => ?_
      -- the test field `1_s eᵢ`
      have hAm : AEStronglyMeasurable (s.indicator fun _ => (Pi.single i 1 : Fin n → ℝ))
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (measurable_const.indicator hs).aestronglyMeasurable
      have hlen1 : len (Pi.single i 1 : Fin n → ℝ) = 1 := by
        rw [len, DE1_single_dot, Pi.single_eq_same, one_mul, Real.sqrt_one]
      have hlenA : MemLp (fun x => len (s.indicator (fun _ => (Pi.single i 1 : Fin n → ℝ)) x))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        refine (hind s hs).congr_norm (DE1_continuous_len.comp_aestronglyMeasurable hAm)
          (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ s
        · simp [hx, hlen1]
        · simp [hx, len, dot]
      obtain ⟨ℓ, hℓ⟩ := exists_dual_of_vectorField (Ω := Ω) hp _ hAm hlenA
      have hdot : ∀ (z : SobolevSpace Ω p),
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (s.indicator (fun _ => (Pi.single i 1 : Fin n → ℝ)) x)
            (WithLp.ofLp (z.grad x)) = ∫ x in s, z.grad x i ∂(volume.restrict (Ω : Set (Fin n →
                ℝ))) := by
        intro z
        rw [← hsint s hs]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx, DE1_single_dot, one_mul]
        · simp only [Set.indicator_of_notMem hx, zero_mul]
          simp [dot]
      have h1 : Tendsto (fun j => ∫ x in s, (v (ψ j)).grad x i ∂(volume.restrict
          (Ω : Set (Fin n → ℝ)))) atTop
          (𝓝 (∫ x in s, (V0 : SobolevSpace Ω p).grad x i ∂(volume.restrict
            (Ω : Set (Fin n → ℝ))))) := by
        rw [← hdot, (hℓ V0).2]
        exact (hweak ℓ).congr fun j => by rw [← hdot, (hℓ ⟨v (ψ j), hv0 (ψ j)⟩).2]
      have h2 : Tendsto (fun j => ∫ x in s, (v (ψ j)).grad x i ∂(volume.restrict
          (Ω : Set (Fin n → ℝ)))) atTop
          (𝓝 (∫ x in s, G' x i ∂(volume.restrict (Ω : Set (Fin n → ℝ))))) := by
        refine tendsto_integral_of_L1 _ hGii.integrableOn.aestronglyMeasurable
          (Eventually.of_forall fun j =>
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp
              ((Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1))).integrableOn) ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvit
          (fun j => bot_le) fun j => ?_
        have hm : AEStronglyMeasurable
            (fun x => len (WithLp.ofLp ((v (ψ j)).grad x) - WithLp.ofLp (G' x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) :=
          DE1_continuous_len.comp_aestronglyMeasurable
            (((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable _)).sub
              ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hGm))
        rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hm]
        refine (lintegral_mono_set (Set.subset_univ s)).trans ?_
        rw [Measure.restrict_univ]
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (len_nonneg _)]
        exact DE1_abs_apply_le_len (WithLp.ofLp ((v (ψ j)).grad x) - WithLp.ofLp (G' x)) i
      exact tendsto_nhds_unique h1 h2
    filter_upwards [ae_all_iff.2 hcoord] with x hx
    exact PiLp.ext fun i => hx i

end DE1LimitTruncOfNull

/-- Step 4, truncations of the limit at every level: under the hypotheses of
`DE1_limit_trunc_of_null` at all levels, `T_k u ∈ W^{1,p}_0(Ω)` with gradient `1_{|u|<k} G` for
every `k > 0`: choose a level `k' ∈ (k, k + 1)` with `|{|u| = k'}| = 0` (only countably many levels
carry mass) and truncate the limit at level `k'` again by the zero-trace truncation theorem and
its gradient formula. -/
theorem DE1_limit_trunc {n : ℕ} (hn : 1 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).grad x) atTop (𝓝 (G x)))
    (k : ℝ) (hk : 0 < k) :
    ∃ V : SobolevSpace Ω p, V ∈ zeroTraceSubspace Ω p ∧
      V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      ⇑V.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |u x| < k then G x else 0) := by
  -- a level `k' ∈ (k, k + 1)` that is not an atom of `|u|`
  have hcount := Measure.countable_meas_level_set_pos
    (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (continuous_abs.measurable.comp hum.measurable_mk)
  obtain ⟨k', hk'I, hk'a⟩ : ∃ k' ∈ Set.Ioo k (k + 1), k' ∉
      {t : ℝ | 0 < volume.restrict (Ω : Set (Fin n → ℝ)) {a | |hum.mk u a| = t}} := by
    by_contra hcon
    push Not at hcon
    have h1 : volume (Set.Ioo k (k + 1)) ≤ 0 := by
      rw [← hcount.measure_zero volume]
      exact measure_mono hcon
    rw [Real.volume_Ioo] at h1
    have h2 : (0 : ENNReal) < ENNReal.ofReal (k + 1 - k) := ENNReal.ofReal_pos.2 (by linarith)
    exact absurd h1 (not_le.2 h2)
  have hk'0 : 0 < k' := lt_trans hk hk'I.1
  have hnull : volume.restrict (Ω : Set (Fin n → ℝ)) {x | |u x| = k'} = 0 := by
    have h : volume.restrict (Ω : Set (Fin n → ℝ)) {a | |hum.mk u a| = k'} = 0 := by
      by_contra hne
      exact hk'a (pos_iff_ne_zero.2 hne)
    rw [← h]
    refine measure_congr ?_
    filter_upwards [hum.ae_eq_mk] with x hx
    simp only [hx]
  obtain ⟨V', hV'0, hV'v, hV'g⟩ := DE1_limit_trunc_of_null hn hΩ hp hk'0
    (fun j => hC j k' hk'0) hu hG hnull
  obtain ⟨T, -, hT⟩ := continuous_truncW (Ω := Ω) (r := p) k hk
  obtain ⟨hTv, hTg⟩ := hT V'
  refine ⟨T V', truncW_mem_zero k hk hV'0 (hT V'), ?_, ?_⟩
  · filter_upwards [hTv, hV'v] with x h1 h2
    rw [h1, h2, DE1_trunc_trunc hk hk'0 hk'I.1.le]
  · filter_upwards [hTg, hV'v, hV'g] with x h1 h2 h3
    rw [h1, h2, h3]
    by_cases hx : |u x| < k
    · have hx' : |u x| < k' := lt_trans hx hk'I.1
      have hx'' : |trunc k' hk'0 (u x)| < k := (DE1_abs_trunc_lt_iff hk'0 hk'I.1 _).2 hx
      simp only [hx, hx', hx'', ↓reduceIte]
    · have hx'' : ¬ |trunc k' hk'0 (u x)| < k := fun h =>
        hx ((DE1_abs_trunc_lt_iff hk'0 hk'I.1 _).1 h)
      simp only [hx, hx'', ↓reduceIte]

/-- Truncation representatives of the limit: if every truncation `T_k u` lies in
`W^{1,p}_0(Ω)` with gradient `1_{|u|<k} G`, then the truncation representative theorem supplies a
Borel `U` with
`TruncationRep u G U` (the quasi-everywhere clause depends only on the values of the
truncations, so it transfers to the given ones). -/
theorem DE1_truncationRep_of_limit {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {u : (Fin n → ℝ) → ℝ} (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ V ∈ zeroTraceSubspace Ω p,
      V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G) :
    ∃ U : (Fin n → ℝ) → EReal, TruncationRep hn Ω hΩ p hp u G U := by
  obtain ⟨G0, U, hrep, -⟩ := exists_truncationRep hn Ω hΩ p hp u hum fun k hk => by
    obtain ⟨V, hV, hVv, -⟩ := hT k hk
    exact ⟨V, hV, hVv⟩
  obtain ⟨hu, -, hUm, hUu, htr⟩ := hrep
  refine ⟨U, hu, hGm, hUm, hUu, fun k hk => ?_⟩
  obtain ⟨V, hV, hVv, hVg⟩ := hT k hk
  obtain ⟨v, -, hvv, -, hvq⟩ := htr k hk
  exact ⟨V, hV, hVv, hVg, fun vt hvt hvte => hvq vt hvt (hvte.trans (hVv.trans hvv.symm))⟩

/-- Step 4 assembled: energy solutions `w_j ∈ W^{1,p}_0(Ω)` of `-div a(x, Dw_j) = F_j - div g`
with `‖F_j‖₁ ≤ B` and truncation estimates `‖D T_k w_j‖ₚ^p ≤ C k` have a subsequence with
`w_{σ j} → u` and `Dw_{σ j} → G` a.e. on `Ω`; every truncation `T_k u` lies in
`W^{1,p}_0(Ω)` with gradient `1_{|u|<k} G`, and `G`, `U` are truncation representatives of `u`
(`DE1_exists_subseq_ae_of_trunc`, `DE1_exists_subseq_grad_ae`, `DE1_limit_trunc`,
`DE1_truncationRep_of_limit`). -/
theorem DE1_exists_limit {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (hmono : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' → 0 < dot (a x ξ - a x ξ') (ξ - ξ'))
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {F : ℕ → (Fin n → ℝ) → ℝ} {w : ℕ → SobolevSpace Ω p}
    (hF : ∀ j, Integrable (F j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {B : ℝ} (hFB : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |F j x| ≤ B)
    (hw : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (heq : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F j x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ} (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p,
      v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k) :
    ∃ (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
      (U : (Fin n → ℝ) → EReal), StrictMono σ ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (w (σ j)).value x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => WithLp.ofLp ((w (σ j)).grad x)) atTop (𝓝 (G x))) ∧
      TruncationRep hn Ω hΩ p hp u G U ∧
      ∀ (k : ℝ) (hk : 0 < k), ∃ V ∈ zeroTraceSubspace Ω p,
        V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
        (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < k}.indicator G := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨σ1, u, hσ1, hu1⟩ := DE1_exists_subseq_ae_of_trunc hn1 hΩ hp (fun j => (w j).value)
    fun j k hk => by
      obtain ⟨v, hv0, hvv, -, hvg⟩ := hC j k hk
      exact ⟨v, hv0, hvv, hvg⟩
  obtain ⟨σ2, GE, hσ2, hG2⟩ := DE1_exists_subseq_grad_ae hn1 hΩ hp ha hmono
    (F := fun j => F (σ1 j)) (w := fun j => w (σ1 j)) (fun j => hF (σ1 j)) (fun j => hFB (σ1 j))
    (fun j => hw (σ1 j)) (fun j => heq (σ1 j)) (fun j => hC (σ1 j)) hu1
  have hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w (σ1 (σ2 j))).value x) atTop (𝓝 (u x)) :=
    hu1.mono fun x hx => hx.comp hσ2.tendsto_atTop
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aemeasurable_of_tendsto_metrizable_ae' (fun j => (Lp.aestronglyMeasurable _).aemeasurable) hu
  have hGEm : AEStronglyMeasurable GE (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae _ (fun j => Lp.aestronglyMeasurable _) hG2
  have hT : ∀ (k : ℝ) (hk : 0 < k), ∃ V ∈ zeroTraceSubspace Ω p,
      V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator (fun x => WithLp.ofLp (GE x)) := by
    intro k hk
    obtain ⟨V, hV, hVv, hVg⟩ := DE1_limit_trunc hn1 hΩ hp (w := fun j => w (σ1 (σ2 j)))
      (fun j => hC (σ1 (σ2 j))) hum hu hG2 k hk
    refine ⟨V, hV, hVv, ?_⟩
    filter_upwards [hVg] with x hx
    rw [hx]
    by_cases h : |u x| < k
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (show x ∈ {x | |u x| < k} from h)]
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from h),
        WithLp.ofLp_zero]
  obtain ⟨U, hU⟩ := DE1_truncationRep_of_limit hn Ω hΩ p hp hum
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hGEm) hT
  exact ⟨σ1 ∘ σ2, u, fun x => WithLp.ofLp (GE x), U, hσ1.comp hσ2, hu,
    hG2.mono fun x hx => ((PiLp.continuous_ofLp 2 _).tendsto _).comp hx, hU, hT⟩

end PLaplace.DMOP

end
