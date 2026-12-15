/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# Helpers for `gridJourney_condMean`

The mean of the grid journey excess is bounded by assembling the almost sure decomposition `Q = D₁ +
D₂ + (P(end) -
P(start))` of the journey into two leg defects and a potential difference. The potential difference
is integrable with
mean zero. The supremum of the defects of all forward subintervals of a covering window is bounded
pathwise by the sum
of the defects of the periods of the window. This sum is integrable, so that no measurability of the
supremum itself
is needed, and its mean is at most the number of periods times `β - 1`. Every leg defect is bounded
by such a sum
and the journey excess is measurable, hence integrable, with the stated bound on its mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.GridJourneyCondMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Every road copy reads one of the two admissible roads of the pair. -/
theorem exists_rule (π : RoadPair P g n) (c : RoadCopy Λ) :
    ∃ R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U,
      ∀ x : World π.U Λ, copyWalk π c x =
        translateWalk (R.rule (CopyPeriodDefectMeanAux.copyInput π c x)) c.shift := by
  obtain ⟨b, s, l⟩ := c
  cases b
  · exact ⟨π.roadA, fun x => rfl⟩
  · exact ⟨π.roadB, fun x => rfl⟩

/-- The value `β` of a pair is at least `1`. -/
theorem one_le_value {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ)
  (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ) (π : RoadPair P g n) :
    0 ≤ π.value - 1 := by
  have h := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
  simp only [RoadPair.value, add_sub_cancel_left]
  exact le_max_of_le_left h

/-- The defects of all forward subintervals of the window `[i₀, i₁]` of a prepared copy are almost
surely
nonnegative and bounded by the integrable sum of the defects of the `i₁ - i₀` periods of the
  window, whose mean is at
most `(i₁ - i₀)(β - 1)`. -/
theorem window_majorant {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ)
    (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ) (π : RoadPair P g n)
    (c : RoadCopy Λ) (i₀ i₁ : ℤ) (hi : i₀ ≤ i₁) :
    ∃ G : World π.U Λ → ℝ, Integrable G (worldLaw P π.U Λ) ∧
      ∫ x, G x ∂(worldLaw P π.U Λ) ≤ ((i₁ - i₀ : ℤ) : ℝ) * (π.value - 1) ∧
      ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ a b : ℝ, copyCut π c x i₀ ≤ a → a ≤ b → b ≤ copyCut π c x i₁ →
        0 ≤ occurrenceDefect f.h n x.1 (copyWalk π c x) a b ∧
        occurrenceDefect f.h n x.1 (copyWalk π c x) a b ≤ G x := by
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have htrack := prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hpot := (potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).1
  have hqin := CopyPeriodDefectMeanAux.measurePreserving_copyInput hPF π c hlaw
  have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
  have hmean := copyPeriodDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π c
  obtain ⟨R, hrule⟩ := exists_rule π c
  have hint : ∀ k : ℤ, Integrable (fun x : World π.U Λ =>
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x k) (copyCut π c x (k + 1)))
      (worldLaw P π.U Λ) := fun k =>
    CoveringDefectMeanAux.integrable_defect hPF π c R hrule hqin htrack hpot k
  have hle : ∀ k : ℤ, ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x k)
      (copyCut π c x (k + 1)) ∂(worldLaw P π.U Λ) ≤ π.value - 1 := by
    intro k
    rw [hmean k]
    simp only [RoadPair.value, add_sub_cancel_left]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine ⟨fun x => ∑ k ∈ Finset.Ico i₀ i₁, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c
  x k)
      (copyCut π c x (k + 1)), integrable_finsetSum _ fun k _ => hint k, ?_, ?_⟩
  · rw [integral_finsetSum _ fun k _ => hint k]
    have hnat : (((i₁ - i₀).toNat : ℕ) : ℝ) = ((i₁ - i₀ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hi)]
    calc ∑ k ∈ Finset.Ico i₀ i₁, ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x k)
          (copyCut π c x (k + 1)) ∂(worldLaw P π.U Λ)
        ≤ ∑ _k ∈ Finset.Ico i₀ i₁, (π.value - 1) := Finset.sum_le_sum fun k _ => hle k
      _ = ((i₁ - i₀ : ℤ) : ℝ) * (π.value - 1) := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hnat]
  · have hpath' := (CopyPeriodDefectMeanAux.measurePreserving_world_fst π.U
  Λ).quasiMeasurePreserving.ae hpath
    filter_upwards [hpath'] with x hx a b h1 h2 h3
    exact hx (copyWalk π c x) i₀ i₁ a b h1 h2 h3

/-- The grid journey excess is integrable, with mean at most `(d + 6) β`, where `d` is its nominal
length: the
excess is measurable, its decomposition into two leg defects and a potential difference holds
  almost surely, each leg
defect is bounded by an integrable sum of period defects, and the potential difference is
  integrable with mean zero. -/
theorem journey_integral_bound {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
(p : ℝ)
    (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ) (π : RoadPair P g n)
    (i j i' j' : ℤ) (hii : i ≤ i') (hjj : j ≤ j')
    (hmeas : Measurable (fun x : World π.U (Bool × ℤ) => (gridJourneyExcess π i j i' j' x).getD 0))
    (hdec : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∃ (r D₁ D₂ : ℝ) (a₁ a₂ b₂ b₃ : ℤ),
          gridJourneyExcess π i j i' j' x = some r ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
          D₁ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (false, j)) x) (a₁ : ℝ) (a₂ :
          ℝ) ∧
          D₂ = occurrenceDefect f.h n x.1 (copyWalk π (gridRoad g n 0 (true, i')) x) (b₂ : ℝ) (b₃ :
          ℝ) ∧
          copyCut π (gridRoad g n 0 (false, j)) x ((i : ℝ) - 1) ≤ (a₁ : ℝ) ∧ a₁ ≤ a₂ ∧
          (a₂ : ℝ) ≤ copyCut π (gridRoad g n 0 (false, j)) x ((i' : ℝ) + 1) ∧
          copyCut π (gridRoad g n 0 (true, i')) x ((j : ℝ) - 1) ≤ (b₂ : ℝ) ∧ b₂ ≤ b₃ ∧
          (b₃ : ℝ) ≤ copyCut π (gridRoad g n 0 (true, i')) x ((j' : ℝ) + 1) ∧
          r = D₁ + D₂ +
            (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
              ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0))
    (hI₁ : Integrable
      (fun x : World π.U (Bool × ℤ) =>
        ((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
      (worldLaw P π.U (Bool × ℤ)))
    (hI₂ : Integrable
      (fun x : World π.U (Bool × ℤ) =>
        ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
      (worldLaw P π.U (Bool × ℤ)))
    (hEq : ∫ x : World π.U (Bool × ℤ),
        ((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0
          ∂(worldLaw P π.U (Bool × ℤ)) =
      ∫ x : World π.U (Bool × ℤ),
        ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0
          ∂(worldLaw P π.U (Bool × ℤ))) :
    Integrable (fun x : World π.U (Bool × ℤ) => (gridJourneyExcess π i j i' j' x).getD 0)
        (worldLaw P π.U (Bool × ℤ)) ∧
      ∫ x : World π.U (Bool × ℤ), (gridJourneyExcess π i j i' j' x).getD 0 ∂(worldLaw P π.U (Bool ×
      ℤ)) ≤
        (((i' - i : ℤ) : ℝ) + ((j' - j : ℤ) : ℝ) + 6) * π.value := by
  obtain ⟨G₁, hG₁i, hG₁m, hG₁⟩ := window_majorant hPF p hp hMoment hAtom hμ π
    (gridRoad g n 0 (false, j)) (i - 1) (i' + 1) (by omega)
  obtain ⟨G₂, hG₂i, hG₂m, hG₂⟩ := window_majorant hPF p hp hMoment hAtom hμ π
    (gridRoad g n 0 (true, i')) (j - 1) (j' + 1) (by omega)
  have hβ := one_le_value hPF p hp hMoment hAtom hμ π
  have hPd := hI₁.sub hI₂
  have e1 : ((i - 1 : ℤ) : ℝ) = (i : ℝ) - 1 := by push_cast; ring
  have e2 : ((i' + 1 : ℤ) : ℝ) = (i' : ℝ) + 1 := by push_cast; ring
  have e3 : ((j - 1 : ℤ) : ℝ) = (j : ℝ) - 1 := by push_cast; ring
  have e4 : ((j' + 1 : ℤ) : ℝ) = (j' : ℝ) + 1 := by push_cast; ring
  have hkey : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      0 ≤ (gridJourneyExcess π i j i' j' x).getD 0 -
          (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
            ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0) ∧
        (gridJourneyExcess π i j i' j' x).getD 0 -
          (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
            ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0) ≤
          G₁ x + G₂ x := by
    filter_upwards [hdec, hG₁, hG₂] with x hx hA hB
    obtain ⟨r, D₁, D₂, a₁, a₂, b₂, b₃, hr, hD₁, hD₂, hDe₁, hDe₂, h1, h2, h3, h4, h5, h6, hrr⟩ := hx
    have hA' :=
      hA (a₁ : ℝ) (a₂ : ℝ) (by rw [e1]; exact h1) (by exact_mod_cast h2) (by rw [e2]; exact h3)
    have hB' :=
      hB (b₂ : ℝ) (b₃ : ℝ) (by rw [e3]; exact h4) (by exact_mod_cast h5) (by rw [e4]; exact h6)
    rw [← hDe₁] at hA'
    rw [← hDe₂] at hB'
    rw [hr]
    simp only [Option.getD_some]
    constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
  have hJint : Integrable (fun x : World π.U (Bool × ℤ) => (gridJourneyExcess π i j i' j' x).getD 0)
      (worldLaw P π.U (Bool × ℤ)) := by
    refine Integrable.mono' ((hG₁i.add hG₂i).add hPd.abs) hmeas.aestronglyMeasurable ?_
    filter_upwards [hkey] with x hx
    obtain ⟨h0, h1⟩ := hx
    have h2 := neg_abs_le
      (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
        ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
    have h3 := le_abs_self
      (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
        ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hJint, ?_⟩
  have hint3 : Integrable (fun x : World π.U (Bool × ℤ) => G₁ x + G₂ x +
      (((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0 -
        ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0))
      (worldLaw P π.U (Bool × ℤ)) := (hG₁i.add hG₂i).add hPd
  have hle := integral_mono_ae hJint hint3 (by
    filter_upwards [hkey] with x hx
    obtain ⟨h0, h1⟩ := hx
    linarith)
  have h1 := integral_add (hG₁i.add hG₂i) hPd
  have h2 := integral_add hG₁i hG₂i
  have h3 := integral_sub hI₁ hI₂
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3, hEq, sub_self, add_zero] at hle
  have e5 : ((i' + 1 - (i - 1) : ℤ) : ℝ) = ((i' - i : ℤ) : ℝ) + 2 := by push_cast; ring
  have e6 : ((j' + 1 - (j - 1) : ℤ) : ℝ) = ((j' - j : ℤ) : ℝ) + 2 := by push_cast; ring
  rw [e5] at hG₁m
  rw [e6] at hG₂m
  have hd₁ : (0 : ℝ) ≤ ((i' - i : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hii
  have hd₂ : (0 : ℝ) ≤ ((j' - j : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hjj
  nlinarith

end AhlbergHoffman.Strict.Improvement.GridJourneyCondMeanAux
