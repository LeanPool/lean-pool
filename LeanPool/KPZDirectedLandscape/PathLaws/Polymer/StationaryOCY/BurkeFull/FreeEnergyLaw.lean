/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Burke
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Probability.Independence.Basic

/-! # Free energy law -/

@[expose] public section

/-!
# Full Burke law for vertical free-energy increments

Z, `cor:Burke` and `eq:vertical`: the logarithmic image of each positive
vertical ratio has the scaled log-Gamma law, jointly independently of the
horizontal processes and the other vertical increments.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Z, `cor:Burke`, in free-energy variables: apply the guarded logarithmic
ratio identity `eq:vertical` to the full Burke law. The full ratio law is the
explicit dependency supplied by the full Burke proof task. -/
theorem burke_full_free_energy_of_deps
    (h_burke_full : ∀ (n : ℕ+) (β : PositiveReal)
      (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
      (x : DownRightPath n),
      iIndepFun (pathOutput x) P ∧
        (∀ k, is_standard_brownian_on (horizontalInterval x k)
          (fun s M => horizontal M x k s) P) ∧
        (∀ i, HasLaw (fun M => G M (x.val i) i)
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
        (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)))
    (n : ℕ+) (β : PositiveReal)
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (freeEnergyOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k)
        (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => V M (x.val i) i) (scaledLogGammaLaw β) P) ∧
      (∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
        ∀ i, 0 < G M (x.val i) i ∧
          V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i)) := by
  -- The ratio version supplies the joint law and the common continuity event.
  obtain ⟨hI, hBrownian, hGamma, hContinuous⟩ := h_burke_full n β P hB hind x
  have hVertical (M : Model β n.val) (i : Fin n.val) :
      0 < G M (x.val i) i ∧
        V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i) := by
    exact ⟨(vertical_ratio_provider M (x.val i) i).1,
      (vertical_ratio_provider M (x.val i) i).2.2⟩
  have hLogMeasurable : Measurable (fun g : ℝ => β.val⁻¹ * Real.log g) :=
    measurable_const.mul Real.measurable_log
  -- Measurable coordinate maps preserve the full process-level independence.
  have hMapped := hI.comp
    (fun j => Sum.rec (motive := fun j => OutputSpace x j → OutputSpace x j)
      (fun _ => id) (fun _ g => β.val⁻¹ * Real.log g) j)
    (by
      intro j
      cases j with
      | inl k => exact measurable_id
      | inr i => exact hLogMeasurable)
  have hFreeIndependent : iIndepFun (freeEnergyOutput x) P := by
    apply hMapped.congr
    intro j
    cases j with
    | inl k => exact Filter.Eventually.of_forall (fun _ => rfl)
    | inr i =>
      exact Filter.Eventually.of_forall (fun M => (hVertical M i).2.symm)
  -- Positivity identifies the real Gamma law with its positive-subtype law.
  have hFreeLaw (i : Fin n.val) :
      HasLaw (fun M => V M (x.val i) i) (scaledLogGammaLaw β) P := by
    have hPositive : ∀ᵐ g ∂gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹, g ∈ Ioi 0 := by
      rw [← (hGamma i).map_eq]
      exact (ae_map_iff (hGamma i).aemeasurable measurableSet_Ioi).2
        (Filter.Eventually.of_forall (fun M => (hVertical M i).1))
    have hSubtypeMap :
        ((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap
          (Subtype.val : PositiveReal → ℝ)).map Subtype.val =
            gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹ := by
      calc
        _ = (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).restrict (Ioi 0) :=
          map_comap_subtype_coe measurableSet_Ioi _
        _ = _ := Measure.restrict_eq_self_of_ae_mem hPositive
    have hLogLaw : HasLaw (fun g : ℝ => β.val⁻¹ * Real.log g)
        (scaledLogGammaLaw β) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) := by
      refine ⟨hLogMeasurable.aemeasurable, ?_⟩
      -- The frozen log-Gamma law maps the positive subtype, with no lost mass.
      unfold scaledLogGammaLaw
      calc
        _ = (((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap
            (Subtype.val : PositiveReal → ℝ)).map Subtype.val).map
              (fun g : ℝ => β.val⁻¹ * Real.log g) :=
          congrArg (fun μ : Measure ℝ => μ.map
            (fun g : ℝ => β.val⁻¹ * Real.log g)) hSubtypeMap.symm
        _ = _ := Measure.map_map hLogMeasurable measurable_subtype_coe
    exact (hLogLaw.fun_comp (hGamma i)).congr
      (Filter.Eventually.of_forall (fun M => (hVertical M i).2))
  -- The deterministic ratio identities hold on the same continuity event.
  have hCommon : ∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
      ∀ i, 0 < G M (x.val i) i ∧
        V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i) := by
    filter_upwards [hContinuous] with M hM
    exact ⟨hM, hVertical M⟩
  exact ⟨hFreeIndependent, hBrownian, hFreeLaw, hCommon⟩

end PathLaws.StationaryOCY

end
