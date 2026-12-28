/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.OneJumpLocalizationAux
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.MetricSpace.Polish

/-! # One jump localization -/

@[expose] public section

/-!
# One-jump localization

Providers for the deterministic absolute bounds and centered cancellation,
and the continuous scalar Gaussian residual, in pinned ZH-E6 §7.6–§7.8.
-/

open MeasureTheory Filter
open scoped Topology

namespace GaussianAnalysis.OneJumpLocalization

/-- The absolute bound is applied inside the test-polymer integral before signed
Fubini; pinned ZH-E6 §7.7, (20). -/
theorem absolute_pairing_bound_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x y t : ℝ) (k : Fin 2) :
    (∀ s i, Integrable (fun z => |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|)) ∧
    Integrable (fun s => ∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) q ∧
    (∫ s, (∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) ∂q) ≤ 3 := by
  -- Every energy component is bounded by one, including the terminal level.
  have hp (i : Fin 2) :
      Continuous (fun p : ℝ × ℝ => levelProfile φ ε y k i p.1 p.2) ∧
      (∀ s z, |levelProfile φ ε y k i s z| ≤ 1) := by
    by_cases hk : k = 0
    · simpa only [levelProfile, ite_eq_left hk] using profile_properties φ ε y i
    · by_cases hi : i = 1
      · have ht := theta_properties φ ε
        simp only [levelProfile, ite_eq_right hk, ite_eq_left hi]
        refine ⟨(ht.1.comp (continuous_const.sub continuous_snd)).sub
          (ht.1.comp continuous_snd.neg), fun s z => ?_⟩
        calc
          _ ≤ |theta φ ε (y - z)| + |theta φ ε (-z)| := abs_sub _ _
          _ ≤ 1 := by linarith only [ht.2.1 (y - z), ht.2.1 (-z)]
      · simp only [levelProfile, ite_eq_right hk, ite_eq_right hi, abs_zero]
        exact ⟨continuous_const, fun _ _ => zero_le_one⟩
  -- Pair the bounded components with the L¹ spatial profiles.
  have hb (s : ℝ) (i : Fin 2) := absolute_profile_bound
    ((hp i).1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (spatial_profile_properties φ ε x t i).2.1 ((hp i).2 s)
  have hbound (s : ℝ) :
      0 ≤ (∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) ∧
      (∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) ≤ 3 := by
    refine ⟨Finset.sum_nonneg fun i _ => integral_nonneg fun z => abs_nonneg _, ?_⟩
    have h0 := (hb s 0).2.trans (by simpa only [one_mul] using
      (spatial_profile_properties φ ε x t 0).2.2)
    have h1 := (hb s 1).2.trans (by simpa only [one_mul] using
      (spatial_profile_properties φ ε x t 1).2.2)
    simp only [Fin.sum_univ_two] at *
    norm_num only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0 h1
    simp only [Function.comp_def, id_eq] at h0 h1
    linarith only [h0, h1]
  have hm : StronglyMeasurable (fun s =>
      ∑ i, ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) := by
    have hsm (i : Fin 2) : StronglyMeasurable (fun s =>
        ∫ z, |levelProfile φ ε y k i s z * spatialProfile φ ε x i t z|) := by
      have hc : Continuous (fun p : ℝ × ℝ =>
          |levelProfile φ ε y k i p.1 p.2 * spatialProfile φ ε x i t p.2|) :=
        (((hp i).1.mul ((spatial_profile_properties φ ε x t i).1.comp continuous_snd)).abs)
      exact hc.stronglyMeasurable.integral_prod_right
    simpa only [Fin.sum_univ_two, Pi.add_apply] using! (hsm 0).add (hsm 1)
  -- The bound holds before averaging over the arbitrary endpoint law.
  refine ⟨fun s i => (hb s i).1,
    Integrable.mono' (integrable_const (3 : ℝ)) hm.aestronglyMeasurable
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hbound s).1] using (hbound s).2), ?_⟩
  calc
    _ ≤ ∫ _ : ℝ, (3 : ℝ) ∂q := integral_mono_of_nonneg
      (Eventually.of_forall fun s => (hbound s).1) (integrable_const 3)
      (Eventually.of_forall fun s => (hbound s).2)
    _ = 3 := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The two centered-density terms have separate absolute bounds before their
cancellation; pinned ZH-E6 §7.8, (21). -/
theorem absolute_centered_bound_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x t : ℝ) :
    (∀ z i, Integrable (fun s => profile φ ε x i s z) q) ∧
    (∀ i, Integrable (fun z => |(profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z|)) ∧
    (∑ i, ∫ z, |(profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q) *
      spatialProfile φ ε x i t z|) ≤ 6 := by
  -- The uncentered profile and its mean each have absolute bound one.
  have hb (i : Fin 2) := absolute_profile_bound
    (centered_profile_properties φ ε q x t i).2.1
    (spatial_profile_properties φ ε x t i).2.1
    (centered_profile_properties φ ε q x t i).2.2
  refine ⟨fun z i => (profile_probability_bound φ ε q x i z).1,
    fun i => (hb i).1, ?_⟩
  -- Their sum costs two times the total spatial mass, namely six.
  have h0 := (hb 0).2.trans (mul_le_mul_of_nonneg_left
    (spatial_profile_properties φ ε x t 0).2.2 (by norm_num : (0 : ℝ) ≤ 2))
  have h1 := (hb 1).2.trans (mul_le_mul_of_nonneg_left
    (spatial_profile_properties φ ε x t 1).2.2 (by norm_num : (0 : ℝ) ≤ 2))
  simp only [Fin.sum_univ_two]
  norm_num only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0 h1
  linarith only [h0, h1]

/-- Centering removes the terminal anchor before symmetrization. No moment of
the arbitrary endpoint law is assumed; pinned ZH-E6 §7.8, (23). -/
theorem centered_cancellation_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x : ℝ) (i : Fin 2) :
    (∀ z, Integrable (fun s => profile φ ε x i s z) q) ∧
    (∀ t, Integrable (fun z => (profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z)) ∧
    Integrable (fun t => ∫ z, (profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) * spatialProfile φ ε x i t z) q ∧
    (∫ t, (∫ z, (profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q) *
      spatialProfile φ ε x i t z) ∂q) = 0 := by
  have ht := theta_properties φ ε
  have hl := theta_limits φ ε
  -- Use the bulk profile, or the terminal primitive with its anchor removed.
  let f : ℝ → ℝ → ℝ := fun t z => if i = 0 then profile φ ε x i t z
    else theta φ ε (x + t - z)
  have hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    by_cases hi : i = 0
    · simpa only [f, ite_eq_left hi, Function.uncurry] using
        (profile_properties φ ε x i).1
    · simpa only [f, ite_eq_right hi, Function.comp_def] using!
        ht.1.comp ((continuous_const.add continuous_fst).sub continuous_snd)
  have hb (t z : ℝ) : |f t z| ≤ 1 := by
    dsimp only [f]
    split_ifs with hi
    · exact (profile_properties φ ε x i).2 t z
    · exact (ht.2.1 _).trans (by norm_num)
  have hh : Continuous (fun p : ℝ × ℝ => spatialProfile φ ε x i p.1 p.2) := by
    have hc := (φ.rescale_properties_provider ε).1.continuous
    by_cases hi : i = 0
    · simpa only [spatialProfile, ite_eq_left hi, Pi.sub_apply, Function.comp_def] using!
        (hc.comp ((continuous_const.add continuous_fst).sub continuous_snd)).sub
          (hc.comp (continuous_const.sub continuous_snd))
    · simpa only [spatialProfile, ite_eq_right hi, Function.comp_def] using!
        hc.comp ((continuous_const.add continuous_fst).sub continuous_snd)
  have hd (t z : ℝ) : HasDerivAt (f t) (-spatialProfile φ ε x i t z) z := by
    have hshift (a : ℝ) : HasDerivAt (fun z => theta φ ε (a - z))
        (-φ.rescale ε (a - z)) z := by
      simpa only [Function.comp_def, mul_neg_one] using!
        (ht.2.2 (a - z)).comp z ((hasDerivAt_id z).const_sub a)
    by_cases hi : i = 0
    · simpa only [f, profile, spatialProfile, ite_eq_left hi, Pi.sub_apply,
        neg_sub_neg, neg_sub] using! (hshift (x + t)).sub (hshift x)
    · simpa only [f, spatialProfile, ite_eq_right hi] using hshift (x + t)
  -- The bulk products vanish at both ends; terminal products have equal limits.
  have hanti : ∀ s t, Integrable (fun z => f s z * spatialProfile φ ε x i t z) ∧
      (∫ z, f s z * spatialProfile φ ε x i t z) =
      -(∫ z, f t z * spatialProfile φ ε x i s z) := by
    have htop (a : ℝ) : Tendsto (fun z => theta φ ε (a - z)) atTop (𝓝 (-(1 / 2))) :=
      hl.2.comp (by simpa only [sub_eq_add_neg] using!
        tendsto_atBot_add_const_left _ a tendsto_neg_atTop_atBot)
    have hbot (a : ℝ) : Tendsto (fun z => theta φ ε (a - z)) atBot (𝓝 (1 / 2)) :=
      hl.1.comp (by simpa only [sub_eq_add_neg] using!
        tendsto_atTop_add_const_left _ a tendsto_neg_atBot_atTop)
    by_cases hi : i = 0
    · apply pairing_antisymmetric_of_boundary hf hb
        (fun t => (spatial_profile_properties φ ε x t i).2.1) hd
        (a := 0) (b := 0)
      · intro t
        simpa only [f, profile, ite_eq_left hi, sub_self] using!
          (hbot (x + t)).sub (hbot x)
      · intro t
        simpa only [f, profile, ite_eq_left hi, sub_self] using!
          (htop (x + t)).sub (htop x)
      · rfl
    · apply pairing_antisymmetric_of_boundary hf hb
        (fun t => (spatial_profile_properties φ ε x t i).2.1) hd
        (a := 1 / 2) (b := -(1 / 2))
      · intro t
        simpa only [f, ite_eq_right hi] using hbot (x + t)
      · intro t
        simpa only [f, ite_eq_right hi] using htop (x + t)
      · ring
  have hcancel := centered_pairing_cancellation q hf hh hb
    (fun t => (spatial_profile_properties φ ε x t i).2.1)
    (fun t => (spatial_profile_properties φ ε x t i).2.2.trans (by split_ifs <;> norm_num)) hanti
  -- The terminal anchor cancels pointwise against its probability average.
  have heq (t z : ℝ) : profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q =
      f t z - ∫ s, f s z ∂q := by
    by_cases hi : i = 0
    · simp only [f, ite_eq_left hi]
    · have hti : Integrable (fun s => theta φ ε (x + s - z)) q :=
        Integrable.mono' (integrable_const (1 / 2 : ℝ))
          (ht.1.comp ((continuous_const.add continuous_id).sub
            continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using ht.2.1 (x + s - z))
      simp only [profile, f, ite_eq_right hi]
      rw [integral_sub hti (integrable_const _), integral_const, probReal_univ, one_smul]
      ring
  refine ⟨fun z => (profile_probability_bound φ ε q x i z).1, ?_, ?_, ?_⟩
  · intro t
    exact (spatial_profile_properties φ ε x t i).2.1.bdd_mul
      (centered_profile_properties φ ε q x t i).2.1
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using (centered_profile_properties φ ε q x t i).2.2 z)
  · simpa only [heq] using hcancel.2.2.1
  · simpa only [heq] using hcancel.2.2.2

/-- Continuous Brownian residuals and their independent scalar coordinate;
pinned ZH-E6 §7.6, construction preceding (19). Interval agreements are for
each deterministic parameter; no simultaneous linear version of `W` is assumed. -/
theorem continuous_residual_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Noise → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (B : Fin 2 → Ω → C(ℝ, ℝ))
    (hB : ∀ i t, ∀ᵐ s ∂P, W (PiLp.single 2 i (orientedIntervalTest t)) s = B i s t)
    (g : {g : Noise // g ≠ 0}) :
    ∃ d : Fin 2 → C(ℝ, ℝ),
      (∀ i u, d i u = inner ℝ (orientedIntervalTest u) (unitDirection g i)) ∧
      (∀ i u, |d i u| ≤ Real.sqrt |u|) ∧
      ProbabilityTheory.IndepFun (W (unitDirection g))
        (fun s i => B i s - W (unitDirection g) s • d i) P := by
  classical
  obtain ⟨he, _hlaw, _hm, hind, hdec⟩ := hW.direction_decomposition_provider P W g
  -- Continuous deterministic Cameron–Martin profiles, with the unit-direction bound.
  let d : Fin 2 → C(ℝ, ℝ) := fun i =>
    ⟨fun u => inner ℝ (orientedIntervalTest u) (unitDirection g i),
      GaussianAnalysis.continuous_orientedIntervalTest.inner continuous_const⟩
  refine ⟨d, fun _ _ => rfl, ?_, ?_⟩
  · intro i u
    have hnorm : ‖orientedIntervalTest u‖ = Real.sqrt |u| := by
      rw [← (orientedIntervalTest_properties_provider u u).2.1,
        Real.sqrt_sq (norm_nonneg _)]
    have hi : ‖unitDirection g i‖ ≤ 1 := (PiLp.norm_apply_le (unitDirection g) i).trans_eq he
    calc
      |d i u| ≤ ‖orientedIntervalTest u‖ * ‖unitDirection g i‖ := by
        change |inner ℝ (orientedIntervalTest u) (unitDirection g i)| ≤ _
        exact abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt |u| := by rw [hnorm]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hi
  · -- Rational evaluations generate continuous-path information.
    let E : (Fin 2 → C(ℝ, ℝ)) → (Fin 2 × ℚ → ℝ) := fun b p => b p.1 p.2
    have hEc : Continuous E := continuous_pi fun p =>
      (continuous_eval_const (p.2 : ℝ)).comp (continuous_apply p.1)
    have hEi : Function.Injective E := by
      intro b c hbc
      funext i
      apply DFunLike.coe_injective
      apply Rat.denseRange_cast.equalizer (b i).continuous (c i).continuous
      exact funext fun r => congrFun hbc (i, r)
    have hE : MeasurableEmbedding E := hEc.measurableEmbedding hEi
    let J : Fin 2 × ℚ → Noise := fun p => PiLp.single 2 p.1 (orientedIntervalTest p.2)
    have hj (i : Fin 2) (u : ℝ) :
        inner ℝ (PiLp.single 2 i (orientedIntervalTest u) : Noise) (unitDirection g) = d i u := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single i]
      · simp only [PiLp.single_apply, ite_true, d, ContinuousMap.coe_mk]
      · intro j _ hji
        simp only [PiLp.single_apply, ite_eq_right hji, inner_zero_left]
      · exact fun hi => (hi (Finset.mem_univ i)).elim
    -- Orthogonal Gaussian coordinates give independence on the countable index set.
    have hiR : ProbabilityTheory.IndepFun (W (unitDirection g))
        (fun s p => orthogonalResidual W g s (J p)) P :=
      hind.comp measurable_id (measurable_pi_iff.mpr fun p => measurable_pi_apply (J p))
    have hae : (fun s p => orthogonalResidual W g s (J p)) =ᵐ[P]
        (fun s => E (fun i => B i s - W (unitDirection g) s • d i)) := by
      have hpoint (p : Fin 2 × ℚ) :
          (fun s => orthogonalResidual W g s (J p)) =ᵐ[P]
          (fun s => E (fun i => B i s - W (unitDirection g) s • d i) p) := by
        filter_upwards [hB p.1 p.2, hdec (J p)] with s hBs hds
        change orthogonalResidual W g s (J p) =
          (B p.1 s) ↑p.2 - W (unitDirection g) s * (d p.1) ↑p.2
        rw [hBs, hj] at hds
        linarith only [hds]
      exact ae_all_iff.mpr hpoint |>.mono fun s hs => funext hs
    -- A measurable inverse of rational evaluation transfers independence to paths.
    have hiPath := hiR.comp measurable_id hE.measurable_invFun
    apply hiPath.congr (Eventually.of_forall fun _ => rfl)
    filter_upwards [hae] with s hs
    calc
      _ = hE.invFun (E (fun i => B i s - W (unitDirection g) s • d i)) :=
        congrArg hE.invFun hs
      _ = _ := by
        simpa only [Pi.sub_apply] using!
          hE.leftInverse_invFun (fun i => B i s - W (unitDirection g) s • d i)

end GaussianAnalysis.OneJumpLocalization
