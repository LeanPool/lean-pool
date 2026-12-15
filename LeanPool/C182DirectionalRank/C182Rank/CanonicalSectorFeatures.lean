/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.PhysicalPocketTraceBound
public import LeanPool.C182DirectionalRank.C182Rank.EuclideanDilation

/-! Reproducing vectors live in the exact closed Paley–Wiener sector. Their
inner products give the positive cyclic Fourier wave with no Fourier scale
or phase identified by assumption. -/

@[expose] public section

noncomputable section
open MeasureTheory FourierTransform Filter Set
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace C182Rank
open U22P U22V

/-- Frequency band transported from the physical product to the Euclidean chart. -/
def chartBand {d : ℕ} (Ω : Set (TensorSpace (d + 1) × ℝ)) : Set (capChart d) :=
  WithLp.ofLp ⁻¹' Ω
theorem chartBand_measurable {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) : MeasurableSet (chartBand Ω) :=
  (WithLp.volume_preserving_ofLp _ _).measurable hΩ
theorem chartBand_finite {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (fΩ : capMeasure d Ω < ⊤) :
    volume (chartBand Ω) < ⊤ :=
  ((WithLp.volume_preserving_ofLp _ _).measure_preimage hΩ.nullMeasurableSet).trans_lt fΩ

/-- Pullback of a chart L² function to the physical product by the measure-preserving chart. -/
def chartInverse (d : ℕ) (w : chartHilbert d) : capHilbert d :=
  Lp.compMeasurePreservingₗᵢ ℂ (WithLp.toLp 2) (WithLp.volume_preserving_toLp _ _) w

theorem chartPhysical_chartInverse (d : ℕ) (w : chartHilbert d) :
    chartPhysical d (chartInverse d w) = w := by
  let E := (MeasurableEquiv.toLp 2 (TensorSpace (d+1) × ℝ))
  have rep1 := Lp.coeFn_compMeasurePreserving w (WithLp.volume_preserving_toLp (TensorSpace (d+1))
      ℝ)
  have rep2 := Lp.coeFn_compMeasurePreserving (chartInverse d w)
    (WithLp.volume_preserving_ofLp (TensorSpace (d+1)) ℝ)
  have he := ((WithLp.volume_preserving_ofLp (TensorSpace (d+1))
      ℝ).quasiMeasurePreserving.tendsto_ae) rep1
  apply Lp.ext
  filter_upwards [rep2, he] with z hz hw
  change chartPhysical d (chartInverse d w) z = chartInverse d w (E.symm z) at hz
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hw
  change chartInverse d w (E.symm z) = w (E (E.symm z)) at hw
  rw [hz, hw, E.apply_symm_apply]

theorem chartFourier_inverse (d : ℕ) (w : chartHilbert d) :
    chartFourier d (chartInverse d (𝓕⁻ w)) = w := by
  change (𝓕 (chartPhysical d (chartInverse d (𝓕⁻ w))) : chartHilbert d) = w
  rw [chartPhysical_chartInverse, fourier_fourierInv_eq]

theorem evaluationVec_rep {d : ℕ} {Q : Set (capChart d)} (hQ : MeasurableSet Q)
    (hfin : volume Q < ⊤) (x : capChart d) :
    ⇑(evaluationVec Q hQ hfin x) =ᵐ[volume] Q.indicator ⇑(bandWave (-(2*Real.pi)) x) := by
  unfold evaluationVec
  exact MemLp.coeFn_toLp _

/-- Band-limited evaluation vector, transported to the physical sector by inverse Fourier
transform. -/
def sectorEvaluation {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (hfin : capMeasure d Ω < ⊤) (x : capChart d) : pocketSector d Ω := by
  let w := evaluationVec (chartBand Ω) (chartBand_measurable hΩ) (chartBand_finite hΩ hfin) x
  refine ⟨chartInverse d (𝓕⁻ w), (in_sector_iff hΩ _).mpr ?_⟩
  rw [chartFourier_inverse]
  filter_upwards [evaluationVec_rep (chartBand_measurable hΩ) (chartBand_finite hΩ hfin)
      x] with z hz hnot
  change w z = 0
  rw [hz, indicator_of_notMem (show z ∉ chartBand Ω from hnot)]

theorem chartFourier_sectorEvaluation {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (hfin : capMeasure d Ω < ⊤) (x : capChart d) :
    chartFourier d (sectorEvaluation hΩ hfin x).val =
      evaluationVec (chartBand Ω) (chartBand_measurable hΩ) (chartBand_finite hΩ hfin) x :=
  chartFourier_inverse d _

theorem sectorEvaluation_inner_ae {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (hfin : capMeasure d Ω < ⊤) (v : pocketSector d Ω) :
    ⇑v.val =ᵐ[capMeasure d] fun x => ⟪sectorEvaluation hΩ hfin (WithLp.toLp 2 x), v⟫_ℂ := by
  filter_upwards [sector_point_rep hΩ hfin v] with x hx
  rw [hx]
  change _ = ⟪(sectorEvaluation hΩ hfin (WithLp.toLp 2 x)).val, v.val⟫_ℂ
  rw [← (chartFourier d).inner_map_map]
  rw [chartFourier_sectorEvaluation]
  rfl

theorem sectorEvaluation_inner {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (hfin : capMeasure d Ω < ⊤) (x y : capChart d) :
    ⟪sectorEvaluation hΩ hfin x, sectorEvaluation hΩ hfin y⟫_ℂ =
      ∫ ξ in chartBand Ω,
        Complex.exp (((2*Real.pi*⟪ξ, x-y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  change ⟪(sectorEvaluation hΩ hfin x).val, (sectorEvaluation hΩ hfin y).val⟫_ℂ = _
  rw [← (chartFourier d).inner_map_map]
  simp only [chartFourier_sectorEvaluation, L2.inner_def]
  rw [← integral_indicator (chartBand_measurable hΩ)]
  apply integral_congr_ae
  filter_upwards [evaluationVec_rep (chartBand_measurable hΩ) (chartBand_finite hΩ hfin) x,
    evaluationVec_rep (chartBand_measurable hΩ) (chartBand_finite hΩ hfin) y] with ξ hx hy
  rw [hx, hy]
  by_cases hξ : ξ ∈ chartBand Ω
  · simp only [indicator_of_mem hξ, RCLike.inner_apply']
    change conj (Complex.exp _) * Complex.exp _ = Complex.exp _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have htwo : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    simp [inner_sub_right, Complex.ofReal_sub, Complex.ofReal_mul, htwo]
    ring
  · simp [indicator_of_notMem hξ]

theorem sectorEvaluation_norm_sq {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)}
    (hΩ : MeasurableSet Ω) (hfin : capMeasure d Ω < ⊤) (x : capChart d) :
    ‖sectorEvaluation hΩ hfin x‖^2 = (capMeasure d).real Ω := by
  change ‖(sectorEvaluation hΩ hfin x).val‖^2 = _
  rw [← (chartFourier d).norm_map (sectorEvaluation hΩ hfin x).val]
  simp only [chartFourier_sectorEvaluation, evaluationVec_norm]
  exact congrArg ENNReal.toReal
    ((WithLp.volume_preserving_ofLp _ _).measure_preimage hΩ.nullMeasurableSet)

end C182Rank
