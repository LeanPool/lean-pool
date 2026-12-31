/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.ShortBlock
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Conditional short-block occupation for the block iteration in [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- The continuous scalar increment path based at zero time. This is the
future-path argument used in the conditioning step of [BI-4.2]. -/
def continuousIncrementPath
    (B : Iic T → Ω → EuclideanSpace ℝ (Fin 1))
    (hc : ∀ ω, Continuous (fun u => B u ω)) (ω : Ω) : C(Iic T, ℝ) :=
  ⟨fun u => B u ω 0 - B ⟨0, T.val_nonneg⟩ ω 0,
    ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp (hc ω)).sub
      continuous_const⟩

/-- The continuous future increment path is measurable and independent
of the specified initial sigma-algebra. This supplies pathwise tests in
[BI-4.2] without choosing conditional probability versions. -/
theorem continuousIncrementPath_measurable_indep
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (hc : ∀ ω, Continuous (fun u => B u ω)) :
    Measurable (continuousIncrementPath B hc) ∧
      Indep (MeasurableSpace.comap (continuousIncrementPath B hc) inferInstance) (ℱ 0) P := by
  have hmΩ : Measurable (continuousIncrementPath B hc) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    have hcoord (v : Iic T) : Measurable (fun ω => B v ω 0) :=
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp
        ((hB.adapted v).mono (ℱ.le _) le_rfl)
    exact (hcoord u).sub (hcoord ⟨0, T.val_nonneg⟩)
  let G := brownianVectorFutureIncrements B (⟨0, T.val_nonneg⟩ : Iic T)
  let Mf := MeasurableSpace.comap G
    (inferInstance : MeasurableSpace (Icc (0 : ℝ≥0) T → EuclideanSpace ℝ (Fin 1)))
  have hG : Measurable[Mf] G := Measurable.of_comap_le le_rfl
  have hm : Measurable[Mf] (continuousIncrementPath B hc) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    have he : Measurable (fun f : Icc (0 : ℝ≥0) T → EuclideanSpace ℝ (Fin 1) =>
        f ⟨u.val, ⟨u.val.val_nonneg, u.property⟩⟩ 0) :=
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp (measurable_pi_apply
        _)
    have hfun : (fun ω => (continuousIncrementPath B hc ω) u) =
        (fun ω => G ω ⟨u.val, ⟨u.val.val_nonneg, u.property⟩⟩ 0) := by
      funext ω
      change B u ω 0 - B ⟨0, T.val_nonneg⟩ ω 0 = (B u ω - B ⟨0, T.val_nonneg⟩ ω) 0
      rw [PiLp.sub_apply]
    rw [hfun]
    exact he.comp hG
  exact ⟨hmΩ, indep_of_indep_of_le_left (hB.indep_future_provider ⟨0, T.val_nonneg⟩) hm.comap_le⟩

/-- The short-block estimate is uniform even with an initial position
and a nonnegative weight measurable in the initial past. This is the
conditioning at block endpoints in [BI-4.2]. -/
theorem brownian_weighted_short_block
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (hc : ∀ ω, Continuous (fun u => B u ω))
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (α : ℝ≥0)
    (hsmall : (α : ℝ) * Real.sqrt ((T : ℝ) / Real.pi) ≤ 1 / 2)
    (D : Ω → ℝ) (hD : Measurable[ℱ 0] D)
    (g : Ω → ℝ≥0∞) (hg : Measurable[ℱ 0] g) :
    (∫⁻ ω, g ω * potentialOccupationExponential α V (fun u => D ω + B u ω 0) ∂P) ≤
      2 * ∫⁻ ω, g ω ∂P := by
  let := hB.probability
  let Z := continuousIncrementPath B hc
  let Φ := fun p : ℝ × C(Iic T, ℝ) =>
    potentialOccupationExponential α V (fun u => p.1 + p.2 u)
  have hp : Measurable (fun p : Iic T × (ℝ × C(Iic T, ℝ)) => p.2.1 + p.2.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p : ℝ × C(Iic T, ℝ) => continuous_const.add p.2.continuous)
      (fun u => measurable_fst.add ((ContinuousMap.measurable_eval u).comp measurable_snd))
  have hΦ : Measurable Φ := (PathLaws.measurable_potentialOccupation_provider V hV
    (fun u (p : ℝ × C(Iic T, ℝ)) => p.1 + p.2 u) hp α).2
  obtain ⟨hZm, hZi⟩ := continuousIncrementPath_measurable_indep hB hc
  change Measurable Z at hZm
  change Indep (MeasurableSpace.comap Z inferInstance) (ℱ 0) P at hZi
  have hzero : ∀ᵐ ω ∂P, ∀ u : Iic T, Z ω u = B u ω 0 := by
    filter_upwards [hB.zero] with ω hω
    intro u
    change B u ω 0 - B ⟨0, T.val_nonneg⟩ ω 0 = B u ω 0
    rw [hω, PiLp.zero_apply, sub_zero]
  -- First freeze both past arguments, then integrate the independent continuous path.
  have hcond := OccupationExponentialAux.lintegral_freeze_independent (ℱ.le 0)
    hD hZm hZi Φ hΦ g hg
  have hbound (d : ℝ) : (∫⁻ w, Φ (d, w) ∂P.map Z) ≤ 2 := by
    have hΦd : Measurable (fun w : C(Iic T, ℝ) => Φ (d, w)) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hΦd hZm]
    have heq : (fun ω => Φ (d, Z ω)) =ᵐ[P]
        fun ω => potentialOccupationExponential α V (fun u => d + B u ω 0) := by
      filter_upwards [hzero] with ω hω
      exact congrArg (potentialOccupationExponential α V) (funext fun u => congrArg (d + ·) (hω u))
    exact (lintegral_congr_ae heq).trans_le
      (PathLaws.brownian_potentialOccupationExponential_short_block_provider hB V hV hmass d α
        hsmall)
  calc
    _ = ∫⁻ ω, g ω * Φ (D ω, Z ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hzero] with ω hω
      exact congrArg (g ω * ·) (congrArg (potentialOccupationExponential α V)
        (funext fun u => congrArg (D ω + ·) (hω u).symm))
    _ = ∫⁻ ω, g ω * (∫⁻ w, Φ (D ω, w) ∂P.map Z) ∂P := hcond
    _ ≤ ∫⁻ ω, g ω * 2 ∂P := lintegral_mono fun ω =>
      mul_le_mul le_rfl (hbound (D ω)) (by positivity) (by positivity)
    _ = _ := by rw [lintegral_mul_const _ (hg.mono (ℱ.le _) le_rfl), mul_comm]

end PathLaws.OccupationExponential
