/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxLocal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean of the cut control (helpers for `cutTail`)

A measurable majorant of the cut control `V_{b,W}` (`cutControl`) of one road with mean at most a
constant
(Part V, Section 7.3 and (7.6)): the finitely many wall bounds `U_{z,W}` (`wallBound`) have mean `≤
(S + 9) C_slope` by
Part V, (4.6), and the gauge and raw-excess suprema are bounded by the local majorant of the gauge
tail estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutTailAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The integer points within max-distance `R` of `b`, as a finite set. -/
def ballF (b : ℤ × ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (b.1 - R) (b.1 + R) ×ˢ Finset.Icc (b.2 - R) (b.2 + R)

theorem mem_ballF {b z : ℤ × ℤ} {R : ℕ} : z ∈ ballF b R ↔ z ∈ chebyshevBall b R := by
  simp only [ballF, Finset.mem_product, Finset.mem_Icc, chebyshevBall, Set.mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem card_ballF (b : ℤ × ℤ) (R : ℕ) : (ballF b R).card = (2 * R + 1) ^ 2 := by
  simp only [ballF, Finset.card_product, Int.card_Icc]
  have h : ((b.1 + R + 1 - (b.1 - R)).toNat) = 2 * R + 1 := by omega
  have h' : ((b.2 + R + 1 - (b.2 - R)).toNat) = 2 * R + 1 := by omega
  rw [h, h']
  ring

section Wall

variable (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ)

/-- The nonnegative integrand of the wall bound: the sum of the absolute corrected period costs. -/
noncomputable def slopeSum (y : World π.U (Bool × ℤ)) : ℝ :=
  ∑ j ∈ Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4) (longitudinal ℓ.1 z + ((S / 2 : ℕ)
    : ℤ) + 4),
    |periodSlope π (gridRoad g n 0 ℓ) y j|

theorem slopeSum_nonneg (y : World π.U (Bool × ℤ)) : 0 ≤ slopeSum π S z ℓ y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem card_slopeRange : (Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
    (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4)).card ≤ S + 9 := by
  rw [Int.card_Icc]
  have h : S / 2 * 2 ≤ S := Nat.div_mul_le_self S 2
  omega

variable {π S rObs z ℓ}

theorem measurable_slopeSum
    (hslope : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) w i)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (slopeSum π S z ℓ) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  unfold slopeSum
  exact Finset.measurable_sum _ fun j _ => (continuous_abs.measurable.comp (hslope j))

theorem wallBound_eq_integral : wallBound π S rObs z ℓ = fun x =>
    (π.value)⁻¹ * condMean P (observationRegion g n rObs z) (slopeSum π S z ℓ) x := rfl

theorem measurable_wallBound
    (hslope : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) w i)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (wallBound π S rObs z ℓ) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hF := measurable_slopeSum (S := S) (z := z) hslope
  rw [wallBound_eq_integral]
  unfold condMean
  exact (((hF.comp (WorldLawIndep.measurable_mergeWorld (observationRegion g n rObs
    z))).stronglyMeasurable
    ).integral_prod_right').measurable.const_mul _

theorem lintegral_wallBound_le (hmp : MergePres P π (Bool × ℤ))
    (hslopeM : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) w i))
    (hβ : 0 < π.value) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hslope : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, ∫⁻ x, ENNReal.ofReal |periodSlope π (gridRoad g n 0 ℓ) x i|
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C₁ * π.value)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∫⁻ x, ENNReal.ofReal (wallBound π S rObs z ℓ x) ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal (((S : ℝ) + 9) * C₁) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hF := measurable_slopeSum (S := S) (z := z) hslopeM
  have hFo : Measurable (fun w : World π.U (Bool × ℤ) => ENNReal.ofReal (slopeSum π S z ℓ w)) :=
    hF.ennreal_ofReal
  set I := observationRegion g n rObs z with hI
  -- Step 1: pointwise bound by the lower integral
  have step1 : ∀ x : World π.U (Bool × ℤ), ENNReal.ofReal (wallBound π S rObs z ℓ x) ≤
      ENNReal.ofReal (π.value)⁻¹ *
        ∫⁻ y, ENNReal.ofReal (slopeSum π S z ℓ (mergeWorld I x y)) ∂(worldLaw P π.U (Bool × ℤ)) :=
          by
    intro x
    rw [wallBound_eq_integral]
    dsimp only
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hβ.le)]
    refine mul_le_mul' le_rfl ?_
    unfold condMean
    by_cases hint : Integrable (fun y => slopeSum π S z ℓ (mergeWorld I x y)) (worldLaw P π.U (Bool
      × ℤ))
    · rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun y => slopeSum_nonneg π S z ℓ _)]
    · rw [integral_undef hint]
      simp
  -- Step 2: Tonelli and the law of the merged world
  have step2 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (slopeSum π S z ℓ (mergeWorld I x y))
        ∂(worldLaw P π.U (Bool × ℤ)) ∂(worldLaw P π.U (Bool × ℤ)) =
      ∫⁻ w, ENNReal.ofReal (slopeSum π S z ℓ w) ∂(worldLaw P π.U (Bool × ℤ)) := by
    rw [← lintegral_prod (fun p : World π.U (Bool × ℤ) × World π.U (Bool × ℤ) =>
      ENNReal.ofReal (slopeSum π S z ℓ (mergeWorld I p.1 p.2)))
      (hFo.comp (WorldLawIndep.measurable_mergeWorld I)).aemeasurable]
    exact (hmp I).lintegral_comp hFo
  -- Step 3: the period slope means
  have step3 : ∫⁻ w, ENNReal.ofReal (slopeSum π S z ℓ w) ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ((Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
        (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4)).card : ℝ≥0∞) * ENNReal.ofReal (C₁ * π.value)
          := by
    have hsum : ∀ w, ENNReal.ofReal (slopeSum π S z ℓ w) = ∑ j ∈ Finset.Icc
        (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4) (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4),
        ENNReal.ofReal |periodSlope π (gridRoad g n 0 ℓ) w j| := fun w =>
      ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    simp_rw [hsum]
    have hj : ∀ j : ℤ, Measurable (fun w : World π.U (Bool × ℤ) =>
        ENNReal.ofReal |periodSlope π (gridRoad g n 0 ℓ) w j|) := fun j =>
      (continuous_abs.measurable.comp (hslopeM j)).ennreal_ofReal
    rw [lintegral_finsetSum _ fun j _ => hj j]
    calc _ ≤ ∑ _j ∈ Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
          (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4), ENNReal.ofReal (C₁ * π.value) :=
        Finset.sum_le_sum fun j _ => hslope j
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∫⁻ x, ENNReal.ofReal (wallBound π S rObs z ℓ x) ∂(worldLaw P π.U (Bool × ℤ))
      ≤ ∫⁻ x, ENNReal.ofReal (π.value)⁻¹ * ∫⁻ y, ENNReal.ofReal (slopeSum π S z ℓ (mergeWorld I x
        y))
        ∂(worldLaw P π.U (Bool × ℤ)) ∂(worldLaw P π.U (Bool × ℤ)) := lintegral_mono step1
    _ = ENNReal.ofReal (π.value)⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (slopeSum π S z ℓ (mergeWorld I x
      y))
        ∂(worldLaw P π.U (Bool × ℤ)) ∂(worldLaw P π.U (Bool × ℤ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (π.value)⁻¹ * ∫⁻ w, ENNReal.ofReal (slopeSum π S z ℓ w)
        ∂(worldLaw P π.U (Bool × ℤ)) := by rw [step2]
    _ ≤ ENNReal.ofReal (π.value)⁻¹ * (((Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
        (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4)).card : ℝ≥0∞) * ENNReal.ofReal (C₁ * π.value))
          :=
        mul_le_mul' le_rfl step3
    _ ≤ ENNReal.ofReal (((S : ℝ) + 9) * C₁) := by
        have hcard := card_slopeRange (S := S) z ℓ
        set N : ℕ := (Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4)
          (longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4)).card with hN
        have hNr : (N : ℝ) ≤ (S : ℝ) + 9 := by exact_mod_cast hcard
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (π.value)⁻¹ * ((N : ℝ) * (C₁ * π.value)) = N * C₁ := by
          field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_right hNr hC₁

end Wall

section Majorant

variable (π : RoadPair P g n) (S rObs K H : ℕ) (aₙ : ℝ) (b : ℤ × ℤ) (ℓ : Bool × ℤ)

/-- The majorant of the cut control: the sum of the finitely many wall bounds plus `a_n⁻¹` times
twice the local
majorant `V` of the gauges and raw excesses. -/
noncomputable def majorant (V : World π.U (Bool × ℤ) → ℝ≥0∞) (x : World π.U (Bool × ℤ)) : ℝ≥0∞ :=
  (∑ z ∈ ballF b (4 * K), ENNReal.ofReal (wallBound π S rObs z ℓ x)) +
    ENNReal.ofReal aₙ⁻¹ * (V x + V x)

variable {π S rObs K H aₙ b ℓ}

theorem cutControl_le_majorant {V : World π.U (Bool × ℤ) → ℝ≥0∞}
    (hV : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      (∀ u : ℝ, (longitudinal ℓ.1 b : ℝ) - (H : ℝ) - 6 ≤ (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u →
        (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u ≤ (longitudinal ℓ.1 b : ℝ) + (H : ℝ) + 6 →
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 ℓ) x u| ≤ V x) ∧
      (∀ u u' : ℝ, (longitudinal ℓ.1 b : ℝ) - (H : ℝ) - 6 ≤
          (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u
      →
        (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u ≤ (longitudinal ℓ.1 b : ℝ) + (H : ℝ) + 6 →
        (longitudinal ℓ.1 b : ℝ) - (H : ℝ) - 6 ≤ (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u' →
        (copyWalk π (gridRoad g n 0 ℓ) x).val.2 u' ≤ (longitudinal ℓ.1 b : ℝ) + (H : ℝ) + 6 →
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 ℓ) x) u u'| ≤ V x)) :
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π S rObs K H aₙ b ℓ x ≤ majorant π S rObs K aₙ b ℓ V x := by
  filter_upwards [hV] with x hx
  unfold cutControl majorant
  refine add_le_add ?_ (mul_le_mul' le_rfl (add_le_add ?_ ?_))
  · refine iSup₂_le fun z hz => ?_
    exact Finset.single_le_sum (f := fun z => ENNReal.ofReal (wallBound π S rObs z ℓ x))
      (fun _ _ => zero_le) (mem_ballF.2 hz)
  · exact iSup₂_le fun u hu => hx.1 u hu.1 hu.2
  · exact iSup₂_le fun u hu => iSup₂_le fun u' hu' => hx.2 u u' hu.1 hu.2 hu'.1 hu'.2

theorem measurable_majorant
    (hslopeM : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) w i))
    {V : World π.U (Bool × ℤ) → ℝ≥0∞}
    (hV : letI := worldMeasurableSpace π.U (Bool × ℤ); Measurable V) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (majorant π S rObs K aₙ b ℓ V) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  unfold majorant
  refine (Finset.measurable_sum _ fun z _ => ?_).add ((hV.add hV).const_mul _)
  exact (measurable_wallBound (S := S) (rObs := rObs) (z := z) hslopeM).ennreal_ofReal

theorem lintegral_majorant_le (hmp : MergePres P π (Bool × ℤ))
    (hslopeM : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) w i))
    (hβ : 0 < π.value) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hslope : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ i : ℤ, ∫⁻ x, ENNReal.ofReal |periodSlope π (gridRoad g n 0 ℓ) x i|
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C₁ * π.value))
    (ha : 0 < aₙ) {V : World π.U (Bool × ℤ) → ℝ≥0∞}
    (hV : letI := worldMeasurableSpace π.U (Bool × ℤ); Measurable V) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hVmean : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∫⁻ x, V x ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C₂ * aₙ)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∫⁻ x, majorant π S rObs K aₙ b ℓ V x ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal (((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁) + 2 * C₂) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hWm : ∀ z : ℤ × ℤ, Measurable (fun x : World π.U (Bool × ℤ) =>
      ENNReal.ofReal (wallBound π S rObs z ℓ x)) := fun z =>
    (measurable_wallBound (S := S) (rObs := rObs) (z := z) hslopeM).ennreal_ofReal
  have hW : Measurable (fun x : World π.U (Bool × ℤ) =>
      ∑ z ∈ ballF b (4 * K), ENNReal.ofReal (wallBound π S rObs z ℓ x)) :=
    Finset.measurable_sum _ fun z _ => hWm z
  have h1 : ∫⁻ x, (∑ z ∈ ballF b (4 * K), ENNReal.ofReal (wallBound π S rObs z ℓ x))
      ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal (((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁)) := by
    rw [lintegral_finsetSum _ fun z _ => hWm z]
    calc _ ≤ ∑ _z ∈ ballF b (4 * K), ENNReal.ofReal (((S : ℝ) + 9) * C₁) :=
          Finset.sum_le_sum fun z _ => lintegral_wallBound_le hmp hslopeM hβ hC₁ hslope
      _ = ((ballF b (4 * K)).card : ℝ≥0∞) * ENNReal.ofReal (((S : ℝ) + 9) * C₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁)) := by
          have hc : (((ballF b (4 * K)).card : ℕ) : ℝ≥0∞) =
              ENNReal.ofReal ((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) := by
            rw [card_ballF, ← ENNReal.ofReal_natCast]
            congr 1
            push_cast
            ring
          rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : ∫⁻ x, ENNReal.ofReal aₙ⁻¹ * (V x + V x) ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal (2 * C₂) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hV]
    calc ENNReal.ofReal aₙ⁻¹ * (∫⁻ x, V x ∂(worldLaw P π.U (Bool × ℤ)) +
          ∫⁻ x, V x ∂(worldLaw P π.U (Bool × ℤ)))
        ≤ ENNReal.ofReal aₙ⁻¹ * (ENNReal.ofReal (C₂ * aₙ) + ENNReal.ofReal (C₂ * aₙ)) :=
          mul_le_mul' le_rfl (add_le_add hVmean hVmean)
      _ = ENNReal.ofReal (2 * C₂) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₂ ha.le) (mul_nonneg hC₂ ha.le),
            ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
          congr 1
          field_simp
          ring
  unfold majorant
  rw [lintegral_add_left hW]
  calc _ ≤ ENNReal.ofReal (((2 * ((4 * K : ℕ) : ℝ) + 1) ^ 2) * (((S : ℝ) + 9) * C₁)) +
        ENNReal.ofReal (2 * C₂) := add_le_add h1 h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end Majorant

end AhlbergHoffman.Strict.Improvement.CutTailAux
