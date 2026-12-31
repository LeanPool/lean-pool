/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.BrownianSymm
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.DriftMix
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.DZForm
import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Dov
import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AiryRows
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AirySheetInputs
import LeanPool.KPZDirectedLandscape.Identification.Transport.FieldEquiv

/-!
# The mixture density for the columns of a pre-landscape

Dauvergne–Zhang (arXiv:2412.13032) §4 compare `M_i(x) = M(x, t; y_i, 1)` near a point `z` with a
Brownian motion of drift at most `C |log r|`. `exists_column_mixture` is that comparison in the
mixture form (ruling R-U7), uniformly in `t ∈ [0, 1 - θ]`, in `z` and in the pre-landscape `μ`:
the increments of the column around `z`, on `[-1, 1]`, are dominated by `C` times a mixture of
drifted Brownian laws whose drift `σ` satisfies `P[|σ| > κ (u + |y| + |z|)] ≤ C e^{-cu}`.

Steps: the column has the directed landscape's law (`map_fieldColumn_eq_dov`), hence is a rescaled
parabolic Airy₂ process `A` (`map_landscapeColumn`); `A(x) + x²` is stationary, so recentring at
`u` adds the drift `-2u`; U7m controls `A` on `[-T, T]` with `T = θ^{-2/3}`; and Brownian motion
is invariant under the 1:2 rescaling up to the drift.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Existence
  KPZIdentification.LandscapeFacts KPZIdentification.Transport PathLaws.DL PathLaws.DL.Draft
  PathLaws.BrownianBridgeGibbs

/-- Removing the parabola. -/
private def detrend (g : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => g x - x ^ 2, by fun_prop⟩

private theorem measurable_detrend : Measurable detrend :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval x).sub measurable_const

/-- Recentring the parabolic Airy₂ process at `u` only adds the drift `-2u`. -/
private theorem map_center_airy {Lens : ProbabilityMeasure LineEnsemble}
    (hLens : IsParabolicAiryLineEnsembleLaw Lens) (u : ℝ) :
    ((Lens : Measure LineEnsemble).map fun F => F 0).map (branchCenter u) =
      ((Lens : Measure LineEnsemble).map fun F => F 0).map
        (addDrift (-2 * u) ∘ branchCenter 0) := by
  have hst := parabolicAiry_detrended_stationary hLens u
  set A : Measure C(ℝ, ℝ) := (Lens : Measure LineEnsemble).map airySheetActualTopRow
  have hΨ : Measurable (addDrift (-2 * u) ∘ branchCenter 0) :=
    (measurable_addDrift _).comp (measurable_branchCenter 0)
  have hA : (Lens : Measure LineEnsemble).map (fun F => F 0) = A.map detrend := by
    rw [Measure.map_map measurable_detrend measurable_airySheet_actualTopRow]
    refine congrArg (fun g => (Lens : Measure LineEnsemble).map g) (funext fun F => ?_)
    ext x
    change F 0 x = F 0 x + x ^ 2 - x ^ 2
    ring
  rw [hA, Measure.map_map (measurable_branchCenter u) measurable_detrend,
    Measure.map_map hΨ measurable_detrend]
  conv_rhs => rw [← hst]
  rw [Measure.map_map (hΨ.comp measurable_detrend) (ErgodicTheory.measurable_curveTimeShift u)]
  refine congrArg (fun g => A.map g) (funext fun g => ?_)
  ext x
  change g (u + x) - (u + x) ^ 2 - (g u - u ^ 2) =
    g (0 + x + u) - (0 + x) ^ 2 - (g (0 + u) - 0 ^ 2) + -2 * u * x
  rw [show (0 : ℝ) + x + u = u + x by ring, zero_add u]
  ring

/-- The rescaled, recentred and drifted window, read from the increments on `[-T, T]`. -/
private noncomputable def windowRead (T c k m : ℝ) (hT : 0 ≤ T) (hk : |k| ≤ T)
    (p : C(Icc (-T) T, ℝ)) : C(Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x => c * (p ⟨k * x, abs_le.1 (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg k) (abs_le.2 x.property)).trans hk)⟩ -
      p ⟨0, neg_nonpos.2 hT, hT⟩ + m * (k * x)), by fun_prop⟩

private theorem measurable_windowRead (T c k m : ℝ) (hT : 0 ≤ T) (hk : |k| ≤ T) :
    Measurable (windowRead T c k m hT hk) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).add
      measurable_const).const_mul c

private theorem windowRead_incrementWindow (T c k m : ℝ) (hT : 0 ≤ T) (hk : |k| ≤ T)
    (f : C(ℝ, ℝ)) :
    windowRead T c k m hT hk (incrementWindow (-T) T f) =
      (branchAffine c k 0 (addDrift m (branchCenter 0 f))).restrict (Icc (-1 : ℝ) 1) := by
  ext x
  change c * (f (k * x) - f (-T) - (f 0 - f (-T)) + m * (k * x)) =
    c * (f (0 + (0 + k * x)) - f 0 + m * (0 + k * x) - (f (0 + 0) - f 0 + m * 0))
  simp only [zero_add]
  ring

private theorem rpow_facts {θ d : ℝ} (hθ : 0 < θ) (hθd : θ ≤ d) (hd1 : d ≤ 1) :
    0 < d ^ ((1 : ℝ) / 3) ∧ d ^ ((1 : ℝ) / 3) ≤ 1 ∧ 0 < d ^ (-(2 : ℝ) / 3) ∧
      d ^ (-(2 : ℝ) / 3) ≤ θ ^ (-(2 : ℝ) / 3) ∧
      (d ^ ((1 : ℝ) / 3)) ^ 2 * d ^ (-(2 : ℝ) / 3) = 1 := by
  have hd : 0 < d := hθ.trans_le hθd
  refine ⟨Real.rpow_pos_of_pos hd _, Real.rpow_le_one hd.le hd1 (by norm_num),
    Real.rpow_pos_of_pos hd _, Real.rpow_le_rpow_of_nonpos hθ hθd (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  norm_num

/-- **Mixture domination for the columns of a pre-landscape**, uniform in the time, the point of
recentring and the pre-landscape. -/
theorem exists_column_mixture {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hM : MarginalFact P) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∀ μ : FieldLaw, IsDLLaw μ →
      ∀ (t : ℝ) (ht : t < 1), 0 ≤ t → t ≤ 1 - θ → ∀ y z : ℝ,
        ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
          (∀ u : ℝ, 0 ≤ u → ρ {σ | κ * (u + |y| + |z|) < |σ|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * u)))) ∧
          ∀ S : Set C(Icc (-1 : ℝ) 1, ℝ), MeasurableSet S →
            (μ : Measure Field) ((fun K =>
                (branchCenter z (fieldColumn t 1 ht y K)).restrict (Icc (-1 : ℝ) 1)) ⁻¹' S) ≤
              ENNReal.ofReal C * branchMix ρ (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S) := by
  obtain ⟨sheet, hsheet, -⟩ := id hP
  obtain ⟨Lens, hLens, -⟩ := exists_lineEnsemble_of_isAirySheet hsheet
  set T := θ ^ (-(2 : ℝ) / 3)
  have hT : 0 < T := Real.rpow_pos_of_pos hθ _
  obtain ⟨C, c, hC, hc, ρ, hρ, htail, hdom⟩ :=
    Dau24.Mixture.airyBrownianMixtureDensity_of_isDirectedLandscapeLaw hP (-T) T (by linarith)
  set A : Measure C(ℝ, ℝ) := (Lens : Measure LineEnsemble).map fun F => F 0
  have hrow : (dovFieldLaw P : Measure Field).map (fieldRow 0 1 zero_lt_one 0) = A := by
    rw [map_dovFieldLaw P (measurable_fieldRow 0 1 zero_lt_one 0)]
    refine (map_landscapeRow hP hLens 0 0 1 zero_lt_one).trans
      (congrArg (fun g => (Lens : Measure LineEnsemble).map g) (funext fun F => ?_))
    ext x
    simp [airyRowRescale]
  refine ⟨C, c, T * (1 + 2 * T), hC, hc, by positivity, fun μ hμ t ht ht0 htθ y z => ?_⟩
  obtain ⟨hq0, hq1, hk0, hkT, hqk⟩ := rpow_facts hθ (by linarith : θ ≤ 1 - t) (by linarith)
  set q := (1 - t) ^ ((1 : ℝ) / 3)
  set k := (1 - t) ^ (-(2 : ℝ) / 3)
  have hkabs : |(-k)| ≤ T := by rwa [abs_neg, abs_of_pos hk0]
  have hsc : q ^ 2 * |(-k)| = 1 := by rw [abs_neg, abs_of_pos hk0]; exact hqk
  set u := (y - z) * k
  let φ : ℝ → ℝ := fun σ => q * -k * (σ + -2 * u)
  have hφ : Measurable φ := (measurable_id.add_const _).const_mul _
  let Ψ : C(ℝ, ℝ) → C(ℝ, ℝ) := fun f => branchAffine q (-k) 0 (addDrift (-2 * u) (branchCenter 0 f))
  have hΨ : Measurable Ψ :=
    (measurable_branchAffine _ _ _).comp ((measurable_addDrift _).comp (measurable_branchCenter 0))
  have hres : Measurable (ContinuousMap.restrict (Icc (-1 : ℝ) 1) : C(ℝ, ℝ) → _) :=
    (ContinuousMap.continuous_restrict _).measurable
  refine ⟨ρ.map φ, ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩,
    fun v hv => ?_, fun S hS => ?_⟩
  · rw [Measure.map_apply hφ (measurableSet_lt measurable_const continuous_abs.measurable)]
    refine (measure_mono fun σ hσ => ?_).trans (htail v hv)
    change T * (1 + 2 * T) * (v + |y| + |z|) < |φ σ| at hσ
    change v < |σ|
    by_contra hle
    rw [not_lt] at hle
    have h1 : |φ σ| ≤ T * |σ + -2 * u| := by
      change |q * -k * (σ + -2 * u)| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hq1).trans hkabs)
        (abs_nonneg _)
    have h2 : |u| ≤ (|y| + |z|) * T := by
      change |(y - z) * k| ≤ _
      rw [abs_mul, abs_of_pos hk0]
      exact mul_le_mul (abs_sub _ _) hkT hk0.le (by positivity)
    have h3 : |σ + -2 * u| ≤ v + 2 * ((|y| + |z|) * T) := by
      have := abs_add_le σ (-2 * u)
      rw [abs_mul, abs_neg, abs_two] at this
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hT.le
    have h5 : 0 ≤ T * (2 * T * v) := by positivity
    have h6 : 0 ≤ T * (|y| + |z|) := by positivity
    nlinarith
  · -- The law of the recentred column.
    have hcol : (μ : Measure Field).map (fun K => branchCenter z (fieldColumn t 1 ht y K)) =
        A.map Ψ := by
      have hresc : Measurable (airyColumnRescale (1 - t) y) :=
        ContinuousMap.measurable_iff_eval.mpr fun x =>
          (ContinuousMap.measurable_eval ((y - x) * (1 - t) ^ (-(2 : ℝ) / 3))).const_mul
            ((1 - t) ^ ((1 : ℝ) / 3))
      have h0 : A.map (airyColumnRescale (1 - t) y) =
          (Lens : Measure LineEnsemble).map fun F => airyColumnRescale (1 - t) y (F 0) :=
        Measure.map_map hresc (measurable_pi_apply 0)
      have h1 : (μ : Measure Field).map (fieldColumn t 1 ht y) =
          A.map (airyColumnRescale (1 - t) y) := by
        rw [map_fieldColumn_eq_dov hμ hP hM ht y,
          map_dovFieldLaw P (measurable_fieldColumn t 1 ht y), h0]
        exact map_landscapeColumn hP hLens y t 1 ht
      have h2 : branchCenter z ∘ airyColumnRescale (1 - t) y =
          branchAffine q (-k) 0 ∘ branchCenter u := by
        funext f
        ext x
        change q * f ((y - (z + x)) * k) - q * f ((y - z) * k) =
          q * (f ((y - z) * k + (0 + -k * x)) - f ((y - z) * k) -
            (f ((y - z) * k + 0) - f ((y - z) * k)))
        rw [show (y - (z + x)) * k = (y - z) * k + (0 + -k * x) by ring, add_zero]
        ring
      change (μ : Measure Field).map (branchCenter z ∘ fieldColumn t 1 ht y) = _
      rw [← Measure.map_map (measurable_branchCenter z) (measurable_fieldColumn t 1 ht y), h1,
        Measure.map_map (measurable_branchCenter z) hresc, h2,
        ← Measure.map_map (measurable_branchAffine _ _ _) (measurable_branchCenter u),
        map_center_airy hLens u, Measure.map_map (measurable_branchAffine _ _ _)
          ((measurable_addDrift _).comp (measurable_branchCenter 0))]
      rfl
    have hcolm : Measurable fun K => branchCenter z (fieldColumn t 1 ht y K) :=
      (measurable_branchCenter z).comp (measurable_fieldColumn t 1 ht y)
    have hinc := measurable_incrementWindow (-T) T
    set Θ := windowRead T q (-k) (-2 * u) hT.le hkabs
    have hΘ : Measurable Θ := measurable_windowRead _ _ _ _ _ _
    have hset : Ψ ⁻¹' (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S) =
        incrementWindow (-T) T ⁻¹' (Θ ⁻¹' S) := by
      ext f
      have h := windowRead_incrementWindow T q (-k) (-2 * u) hT.le hkabs f
      change (Ψ f).restrict (Icc (-1 : ℝ) 1) ∈ S ↔ Θ (incrementWindow (-T) T f) ∈ S
      exact iff_of_eq (congrArg (· ∈ S) h.symm)
    have hSr := hres hS
    calc _ = (A.map Ψ) (ContinuousMap.restrict (Icc (-1 : ℝ) 1) ⁻¹' S) := by
          rw [← hcol, Measure.map_apply hcolm hSr]
          rfl
      _ = (dovFieldLaw P : Measure Field).map
            (fun K => incrementWindow (-T) T (fieldRow 0 1 zero_lt_one 0 K)) (Θ ⁻¹' S) := by
          rw [Measure.map_apply hΨ hSr, hset, ← Measure.map_apply hinc (hΘ hS), ← hrow,
            Measure.map_map hinc (measurable_fieldRow 0 1 zero_lt_one 0)]
          rfl
      _ ≤ _ := hdom _ (hΘ hS)
      _ = _ := by
          have : IsProbabilityMeasure (ρ.map φ) :=
            ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
          rw [branchMix_apply _ hSr, lintegral_map (measurable_brownianLaw_apply hSr) hφ]
          congr 1
          refine lintegral_congr fun σ => ?_
          rw [Measure.map_apply hinc (hΘ hS), ← hset, ← Measure.map_apply hΨ hSr]
          have hlaw : (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map Ψ = brownianLaw 2 (φ σ) := by
            change (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map
              (branchAffine q (-k) 0 ∘ (addDrift (-2 * u) ∘ branchCenter 0)) = _
            rw [← Measure.map_map (measurable_branchAffine _ _ _)
              ((measurable_addDrift _).comp (measurable_branchCenter 0)),
              ← Measure.map_map (measurable_addDrift _) (measurable_branchCenter 0),
              map_branchCenter_brownianLaw, brownianLaw_map_addDrift,
              map_branchAffine_brownianLaw 2 _ 0 hsc]
          rw [hlaw]

end KPZIdentification.DZ.Branching

end
