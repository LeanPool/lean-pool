/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit

/-! # DV airy pair increment symmetries -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

/-- The stationary and symmetric centered signed increments give the symmetry
reduction at the opening of Dauvergne–Virág Lemma 6.1. Its Lean inputs are
`airy_rowProfiles_shifted_grid_law` and `airy_rowProfiles_reflected_grid_law`,
through `actual_top_rows_time_symmetries`. The assumption `_hs` specifies a
positive interval length; the path-law argument works for every `s`. -/
theorem actual_centered_pair_increment_symmetries
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k*r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (j : ℕ) (t s : ℝ) (_hs : 0 < s) :
    P.map (fun L => (L j t + t^2) - (L j (t+s) + (t+s)^2)) =
      P.map (fun L => (L j 0 + 0^2) - (L j s + s^2)) ∧
    P.map (fun L => (L j 0 + 0^2) - (L j s + s^2)) =
      P.map (fun L => -((L j 0 + 0^2) - (L j s + s^2))) := by
  classical
  let proj : LineEnsemble → RowProfiles j := fun L i => L i.val
  have hproj : Measurable proj := (continuous_pi fun i => continuous_apply i.val).measurable
  let Q : ProbabilityMeasure (RowProfiles j) := P.map proj
  have hsym := actual_top_rows_time_symmetries P j hrect
  change (Measure.map (fun f : RowProfiles j => fun i =>
      (f i).comp ⟨fun x => -x, continuous_neg⟩) Q.toMeasure = Q.toMeasure) ∧
    (∀ u : ℝ, Measure.map (fun f : RowProfiles j => fun i =>
      (f i).comp ⟨fun x => x-u, continuous_id.sub continuous_const⟩ +
        ⟨fun x => -2*u*x+u^2, by fun_prop⟩) Q.toMeasure = Q.toMeasure) at hsym
  -- The correction makes the centered observation at x equal that at x-u.
  have station (u : ℝ) :
      P.map (fun L => (L j u + u^2) - (L j (u+s) + (u+s)^2)) =
        P.map (fun L => (L j 0 + 0^2) - (L j s + s^2)) := by
    let T : RowProfiles j → RowProfiles j := fun f i =>
      (f i).comp ⟨fun x => x-u, continuous_id.sub continuous_const⟩ +
        ⟨fun x => -2*u*x+u^2, by fun_prop⟩
    let D : RowProfiles j → ℝ := fun f =>
      (f (Fin.last j) u + u^2) - (f (Fin.last j) (u+s) + (u+s)^2)
    have hT : Measurable T := by
      apply Continuous.measurable
      apply continuous_pi
      intro i
      exact ((ContinuousMap.continuous_precomp
        (⟨fun x : ℝ => x-u, continuous_id.sub continuous_const⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).add continuous_const
    have hD : Measurable D := by
      dsimp [D]
      exact (((ContinuousMap.measurable_eval u).comp (measurable_pi_apply (Fin.last j))).add_const
        _).sub
        (((ContinuousMap.measurable_eval (u+s)).comp (measurable_pi_apply (Fin.last j))).add_const
          _)
    have h := congrArg (fun μ : Measure (RowProfiles j) => μ.map D) (hsym.2 u)
    change (Q.toMeasure.map T).map D = Q.toMeasure.map D at h
    rw [Measure.map_map hD hT] at h
    change (P.toMeasure.map proj).map (D ∘ T) = (P.toMeasure.map proj).map D at h
    rw [Measure.map_map (hD.comp hT) hproj, Measure.map_map hD hproj] at h
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    convert h.symm using 1 <;> congr 1
    all_goals
      funext L
      simp only [Function.comp_def, D, T, proj, Fin.val_last, ContinuousMap.add_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, sub_self, add_sub_cancel_left]
      ring
  constructor
  · exact station t
  · -- Reflection fixes 0 and sends s to -s. The increasing reflected grid
    -- (-s, 0) is read in the order (0, -s), reversing the signed increment.
    let R : RowProfiles j → RowProfiles j := fun f i =>
      (f i).comp ⟨fun x => -x, continuous_neg⟩
    let D : RowProfiles j → ℝ := fun f =>
      (f (Fin.last j) 0 + 0^2) - (f (Fin.last j) s + s^2)
    have hR : Measurable R := (continuous_pi fun i =>
      (ContinuousMap.continuous_precomp (⟨fun x : ℝ => -x, continuous_neg⟩ : C(ℝ, ℝ))).comp
        (continuous_apply i)).measurable
    have hD : Measurable D := by
      dsimp [D]
      exact (((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply (Fin.last j))).add_const
        _).sub
        (((ContinuousMap.measurable_eval s).comp (measurable_pi_apply (Fin.last j))).add_const _)
    have h := congrArg (fun μ : Measure (RowProfiles j) => μ.map D) hsym.1
    change (Q.toMeasure.map R).map D = Q.toMeasure.map D at h
    rw [Measure.map_map hD hR] at h
    change (P.toMeasure.map proj).map (D ∘ R) = (P.toMeasure.map proj).map D at h
    rw [Measure.map_map (hD.comp hR) hproj, Measure.map_map hD hproj] at h
    have href : P.map (fun L => -((L j (-s) + (-s)^2) - (L j 0 + 0^2))) =
        P.map (fun L => (L j 0 + 0^2) - (L j s + s^2)) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      convert h using 1 <;> congr 1
      all_goals
        funext L
        simp only [Function.comp_def, D, R, proj, Fin.val_last, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, neg_zero]
        ring
    -- Stationarity at -s transfers the reversed difference to [0, s].
    have hh := congrArg ProbabilityMeasure.toMeasure
      (congrArg (fun μ : ProbabilityMeasure ℝ => μ.map (fun x => -x)) (station (-s)))
    apply ProbabilityMeasure.toMeasure_injective
    have hrefm := congrArg ProbabilityMeasure.toMeasure href
    simp only [ProbabilityMeasure.toMeasure_map] at hh ⊢ hrefm
    rw [Measure.map_map, Measure.map_map] at hh
    · rw [← hrefm]
      simpa only [Function.comp_def, neg_add_cancel] using hh
    all_goals fun_prop

end PathLaws.DL
