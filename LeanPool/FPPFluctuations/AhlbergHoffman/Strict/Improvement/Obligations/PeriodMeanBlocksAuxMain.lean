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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxWorld
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxRoad
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxEnds
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Measurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.R418.Basic.Plane

/-!
# The mean forward excess of the concatenated road

Source: Part V, Section 9.5. With `bdry` the excess of the road from the first cut of a level to the
first cut of the
nominal level of a selected end: the mean of the forward excess over the period of the concatenated
road is
`M β E V_0` (`forward_mean_eq`), where `M = D / b` is the number of blocks of the period. By
`pathwise_decomp` the period
excess is `β ∑_{m<M} V_m + Y_0 - Y_M` with `Y_m = P_m - ψ_m`; `Y_M = Y_0 ∘ σ` for the translation
`σ` through the period
(`YM_eq`, translation covariance of the road and of the block construction), `Y_0` is integrable
(`integrable_Y0`), and the
means of the `V_m` agree (`integral_blockPrice_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux

open BlockWalkCovarianceAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The integral of a function along a measure preserving map. -/
theorem integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {Ψ : α → β} (hΨ : MeasurePreserving Ψ μ ν) {G : β → ℝ}
    (hG : AEStronglyMeasurable G ν) : ∫ a, G (Ψ a) ∂μ = ∫ b, G b ∂ν := by
  rw [← integral_map hΨ.measurable.aemeasurable (hΨ.map_eq ▸ hG), hΨ.map_eq]

/-- The block prices have the same mean for all blocks (translation covariance). -/
theorem integral_blockPrice_eq (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (L : ℕ) (φ : ℝ)
    (hV0 : Measurable (blockPrice π L φ 0)) (m : ℤ) :
    ∫ x, blockPrice π L φ m x ∂(worldLaw P π.U BlockLabel) =
      ∫ x, blockPrice π L φ 0 x ∂(worldLaw P π.U BlockLabel) := by
  obtain ⟨z₀, hz₀⟩ := π.roadA.period_lattice
  set z : ℤ × ℤ := (m * blockLength L) • z₀ with hzdef
  have hz : toPlane z = ((m * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g) := by
    rw [hzdef, R418.toPlane_zsmul, hz₀]
  have hT := measurePreserving_translateBlockWorld F hPF π z (m * blockLength L) m
  have hae : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      blockPrice π L φ m x = blockPrice π L φ 0 (translateBlockWorld π z (m * blockLength L) m x)
        := by
    filter_upwards [ae_mgood F hPF p hp hMoment hAtom hμ π L φ hz] with x hx
    have := blockPrice_translate hz hx 0
    rwa [zero_add] at this
  rw [integral_congr_ae hae]
  exact AhlbergHoffman.integral_comp_eq hT hV0.aestronglyMeasurable

/-- The excess of the road from the first cut of the level `s` to the first cut of the nominal level
`t / D`.
-/
noncomputable def bdry (h : Plane →L[ℝ] ℝ) (n D : ℕ+) {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane}
  {r : ℝ}
    {U : PrivateField} (R : AdmissibleRoad P (D * n) frame d r U) (q : Config × (U.Index →
      U.Sample))
    (s : ℝ) (t : ℤ) : ℝ :=
  forwardExcess h n q.1 (R.rule q) (cutParameter (R.rule q) s) (cutParameter (R.rule q) ((t : ℝ) /
    D))

/-- The boundary term at the level `1` of a road is the boundary term at the level `0` of the
translated road.
-/
theorem bdry_shift (h : Plane →L[ℝ] ℝ) (n D : ℕ+) {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r
  : ℝ}
    {U : PrivateField} (R : AdmissibleRoad P (D * n) frame d r U) (z : ℤ × ℤ)
    (q : Config × (U.Index → U.Sample))
    (hcov : ∃ k : ℤ, (∀ j : ℤ, (R.rule q).val.1 (j + k) =
        (R.rule (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U.shift z)).val.1 j + z) ∧
      ∀ t : ℝ, (R.rule q).val.2 (t + k) =
        (R.rule (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U.shift z)).val.2 t + ((1 : ℤ) : ℝ))
    (t : ℤ) :
    bdry h n D R q 1 (t + (D : ℤ)) = bdry h n D R (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U.shift z) 0
      t := by
  obtain ⟨k, hv, hc⟩ := hcov
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast D.ne_zero
  have h1 := Roads.cutParameter_translate (p := (R.rule q)) (q := R.rule (q.1 ∘ ⇑(Bridge.edgeShift
    z),
    q.2 ∘ U.shift z)) (k : ℝ) ((1 : ℤ) : ℝ) hc 0
  have h2 := Roads.cutParameter_translate (p := (R.rule q)) (q := R.rule (q.1 ∘ ⇑(Bridge.edgeShift
    z),
    q.2 ∘ U.shift z)) (k : ℝ) ((1 : ℤ) : ℝ) hc ((t : ℝ) / D)
  have hlev : (((t + (D : ℤ) : ℤ) : ℝ) / D) = (t : ℝ) / D + ((1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  unfold bdry
  rw [hlev, h2]
  rw [show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by simp, h1]
  exact CopyPeriodDefectMeanAux.forwardExcess_reindex h n q.1 k z hv _ _

/-- The boundary term at the level `0` is integrable (it is at most the period cost plus a
displacement bound).
-/
theorem integrable_bdry0 (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (D : ℕ+)
    (hD : blockShift L ≤ (D : ℤ)) (U' : PrivateField)
    (Ψ : Config × (U'.Index → U'.Sample) → World π.U BlockLabel)
    (hΨ : MeasurePreserving Ψ (P.prod (Measure.infinitePi U'.law)) (worldLaw P π.U BlockLabel))
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} (R : AdmissibleRoad P (D * n) frame d r
      U') :
    Integrable (fun q => bdry f.h n D R q 0 (selectedEnd π L φ 0 (Ψ q)))
      (P.prod (Measure.infinitePi U'.law)) := by
  have := U'.countable_index
  have (i : U'.Index) := U'.probability i
  have hD0 : (0 : ℝ) < D := by exact_mod_cast D.pos
  have hmeas : Measurable (fun q => bdry f.h n D R q 0 (selectedEnd π L φ 0 (Ψ q))) := by
    unfold bdry
    refine copyMeasurable_forward f.h n (w := fun q => q.1) measurable_fst (R := fun q => R.rule q)
      R.measurable_rule (a := fun q => cutParameter (R.rule q) 0)
      (b := fun q => cutParameter (R.rule q) (((selectedEnd π L φ 0 (Ψ q) : ℤ) : ℝ) / D))
      (Roads.measurable_cutParameter R.measurable_rule 0) ?_
    exact copyMeasurable_select (k := fun q => selectedEnd π L φ 0 (Ψ q))
      ((BlockWalkMeasurableAux.measurable_selectedEnd hPF π L φ 0).comp hΨ.measurable)
      (F := fun j q => cutParameter (R.rule q) ((j : ℝ) / D))
      (fun j => Roads.measurable_cutParameter R.measurable_rule _)
  set K : ℝ := ((D * n : ℕ+) : ℝ) * ‖f.h.comp (frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    (2 * r + 1 * ‖frame d‖) with hK
  refine ((R.finite_period_mean 0).add (integrable_const K)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [R.tracking] with q hq
  set t := selectedEnd π L φ 0 (Ψ q) with ht
  have ht0 : (0 : ℤ) ≤ t := by
    rcases selectedEnd_mem π L φ 0 (Ψ q) with h | h <;> rw [ht, h] <;> simp only [blockShift,
      blockLength] <;> omega
  have hsD : (t : ℤ) ≤ (D : ℤ) := by
    rcases selectedEnd_mem π L φ 0 (Ψ q) with h | h <;> rw [ht, h] <;>
      simp only [blockShift, blockLength] at hD ⊢ <;> omega
  have hs0 : 0 ≤ (t : ℝ) / D := div_nonneg (by exact_mod_cast ht0) hD0.le
  have hs1 : (t : ℝ) / D ≤ 1 := (div_le_one hD0).2 (by exact_mod_cast hsD)
  have hc0 : cutParameter (R.rule q) 0 ≤ cutParameter (R.rule q) ((t : ℝ) / D) :=
    Roads.monotone_cutParameter _ hs0
  have hc1 : cutParameter (R.rule q) ((t : ℝ) / D) ≤ cutParameter (R.rule q) 1 :=
    Roads.monotone_cutParameter _ hs1
  have hper : roadPeriodCost q.1 (R.rule q) 0 = fractionalOccurrenceCost q.1 (R.rule q)
      (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1) := by
    simp only [roadPeriodCost, Int.cast_zero, zero_add]
    rfl
  have hnn := MarkedGaugeMeanAux.fractionalOccurrenceCost_nonneg q.1 (R.rule q)
    (cutParameter (R.rule q) 0) (cutParameter (R.rule q) ((t : ℝ) / D))
  have hle := BlockWalkIntegrableAux.fractionalOccurrenceCost_le (ω := q.1) (R.rule q) hc0 hc1
  have hdisp := MarkedGaugeMeanAux.abs_apply_displacement_le f.h (D * n) frame d r (R.rule q) hq 0
    ((t : ℝ) / D)
  have hdisp' : |f.h (walkPoint (R.rule q) (cutParameter (R.rule q) ((t : ℝ) / D)) -
      walkPoint (R.rule q) (cutParameter (R.rule q) 0))| ≤ K := by
    refine hdisp.trans ?_
    rw [hK]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : |(t : ℝ) / D - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs0]; exact hs1
    nlinarith only [mul_le_mul_of_nonneg_right this (norm_nonneg (frame d))]
  have htilt : |tilt n * f.h (walkPoint (R.rule q) (cutParameter (R.rule q) ((t : ℝ) / D)) -
      walkPoint (R.rule q) (cutParameter (R.rule q) 0))| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (BlockWalkIntegrableAux.abs_tilt_le_one n) (abs_nonneg
      _)).trans
      (by rw [one_mul]; exact hdisp')
  rw [Real.norm_eq_abs]
  unfold bdry forwardExcess
  change |_ - _| ≤ roadPeriodCost q.1 (R.rule q) 0 + K
  rw [hper]
  have := abs_sub (fractionalOccurrenceCost q.1 (R.rule q) (cutParameter (R.rule q) 0)
    (cutParameter (R.rule q) ((t : ℝ) / D))) (tilt n * f.h (walkPoint (R.rule q)
      (cutParameter (R.rule q) ((t : ℝ) / D)) - walkPoint (R.rule q) (cutParameter (R.rule q) 0)))
  rw [abs_of_nonneg hnn] at this
  linarith only [this, hle, htilt]

/-- The boundary term of the period `1` is the boundary term of the translated period `0`, with the
gauges.
-/
theorem YM_eq (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (D : ℕ+) (M : ℕ)
    (hDM : (D : ℤ) = (M : ℤ) * blockLength L) (U' : PrivateField)
    (Ψ : Config × (U'.Index → U'.Sample) → World π.U BlockLabel)
    (hΨ : MeasurePreserving Ψ (P.prod (Measure.infinitePi U'.law)) (worldLaw P π.U BlockLabel))
    (hΨcov : ∀ (k : ℤ) (z : ℤ × ℤ), toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
      directionA g) →
      ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)),
        Ψ (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) = translateBlockWorld π z (k *
          blockLength L) k (Ψ q))
    (R : AdmissibleRoad P (D * n) g.frame (directionA g) ((g.s : ℝ) / 1000) U') (z : ℤ × ℤ)
    (hz : toPlane z = ((D * n : ℕ+) : ℝ) • directionA g) :
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)),
      bdry f.h n D R q 1 (selectedEnd π L φ (M : ℤ) (Ψ q)) - psi π L φ (M : ℤ) (Ψ q) =
        bdry f.h n D R (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) 0
            (selectedEnd π L φ 0 (Ψ (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z))) -
          psi π L φ 0 (Ψ (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z)) := by
  have := U'.countable_index
  have (i : U'.Index) := U'.probability i
  have hzM : toPlane z = (((M : ℤ) * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g) := by
    have : (((M : ℤ) * blockLength L : ℤ) : ℝ) = (D : ℝ) := by exact_mod_cast hDM.symm
    rw [hz, this, smul_smul]
    simp [PNat.mul_coe]
  have hz1 : toPlane z = ((D * n : ℕ+) : ℝ) • (((1 : ℤ) : ℝ) • directionA g) := by rw [hz]; simp
  filter_upwards [R.covariance, hΨcov (M : ℤ) z hzM,
    hΨ.quasiMeasurePreserving.ae (ae_mgood F hPF p hp hMoment hAtom hμ π L φ hzM)] with q hcovq hΨq
      hgood
  obtain ⟨k, hv, hc⟩ := hcovq 1 z hz1
  have hsel := selectedEnd_translate hzM hgood 0
  have hpsi := psi_translate hzM hgood 0
  rw [zero_add] at hsel hpsi
  rw [hΨq, hsel, hpsi]
  have hsh := bdry_shift f.h n D R z q ⟨k, hv, hc⟩ (selectedEnd π L φ 0 (translateBlockWorld π z
    ((M : ℤ) * blockLength L) (M : ℤ) (Ψ q)))
  have e : selectedEnd π L φ 0 (translateBlockWorld π z ((M : ℤ) * blockLength L) (M : ℤ) (Ψ q)) +
      (M : ℤ) * blockLength L = selectedEnd π L φ 0 (translateBlockWorld π z ((M : ℤ) * blockLength
        L)
        (M : ℤ) (Ψ q)) + (D : ℤ) := by rw [hDM]
  rw [e, hsh]

/-- The mean forward excess over a period of the concatenated road is `M β E V_0`. -/
theorem forward_mean_eq (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) (D : ℕ+) (M : ℕ)
    (hDM : (D : ℤ) = (M : ℤ) * blockLength L) (U' : PrivateField)
    (Ψ : Config × (U'.Index → U'.Sample) → World π.U BlockLabel)
    (hΨ : MeasurePreserving Ψ (P.prod (Measure.infinitePi U'.law)) (worldLaw P π.U BlockLabel))
    (hΨ1 : ∀ q : Config × (U'.Index → U'.Sample), (Ψ q).1 = q.1)
    (hΨcov : ∀ (k : ℤ) (z : ℤ × ℤ), toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
      directionA g) →
      ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)),
        Ψ (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) = translateBlockWorld π z (k *
          blockLength L) k (Ψ q))
    (R : AdmissibleRoad P (D * n) g.frame (directionA g) ((g.s : ℝ) / 1000) U')
    (hR : ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)), Concat π L φ D (R.rule q) (Ψ q))
    (hexc : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ (m : ℤ) (w : AnyWalk) (g₀ w₀ g₁ w₁ : ℤ),
      blockWalk π L φ m x = some w →
      primaryNode π L φ (selectedEnd π L φ m x) x = some (g₀, w₀) →
      primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some (g₁, w₁) →
      AnyWalk.excess f.h n x.1 w =
        π.value * blockPrice π L φ m x +
          gaugeAt π (wall g n φ (selectedEnd π L φ (m + 1) x)) (completionWorld π L .primary x) (w₁
            : ℝ) -
          gaugeAt π (wall g n φ (selectedEnd π L φ m x)) (completionWorld π L .primary x) (w₀ : ℝ))
    (hV : ∀ m : ℤ, Measurable (blockPrice π L φ m) ∧
      Integrable (blockPrice π L φ m) (worldLaw P π.U BlockLabel))
    (hψ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => markedGauge π c y i) (worldLaw P π.U (Bool × ℤ)))
    (hQ : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      Integrable (fun y : World π.U (Bool × ℤ) => copyForward π c y i 1) (worldLaw P π.U (Bool ×
        ℤ)))
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (htr : ∀ c : RoadCopy (Bool × ℤ),
      ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), BlockWalkIntegrableAux.CopyTracks π c y) :
    ∫ q, forwardExcess f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1)
        ∂(P.prod (Measure.infinitePi U'.law)) =
      (M : ℝ) * π.value * ∫ x, blockPrice π L φ 0 x ∂(worldLaw P π.U BlockLabel) := by
  have := U'.countable_index
  have (i : U'.Index) := U'.probability i
  set μQ := P.prod (Measure.infinitePi U'.law) with hμQ
  set ν := worldLaw P π.U BlockLabel with hν
  have hLz : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast D.pos
  have hM1 : 1 ≤ (M : ℤ) := by
    by_contra hcon
    have : (M : ℤ) = 0 := by omega
    rw [this, zero_mul] at hDM
    omega
  have hD : blockShift L ≤ (D : ℤ) := by
    simp only [blockShift, blockLength] at hDM ⊢
    nlinarith only [hDM, hM1, hLz]
  obtain ⟨z, hz⟩ := R.period_lattice
  let Y0 : Config × (U'.Index → U'.Sample) → ℝ := fun q =>
    bdry f.h n D R q 0 (selectedEnd π L φ 0 (Ψ q)) - psi π L φ 0 (Ψ q)
  have hint_psi : Integrable (psi π L φ 0) ν := integrable_psi hPF π L φ 0 hψ hQ hmp htr
  have hY0 : Integrable Y0 μQ :=
    (integrable_bdry0 hPF π L φ D hD U' Ψ hΨ R).sub (hΨ.integrable_comp_of_integrable hint_psi)
  have hσ : MeasurePreserving (fun q : Config × (U'.Index → U'.Sample) =>
      (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z)) μQ μQ := by
    have h1 := Roads.measurePreserving_inputShift hPF U' z
    have h2 : (fun q : Config × (U'.Index → U'.Sample) => (q.1 ∘ ⇑(Bridge.edgeShift z),
      q.2 ∘ U'.shift z)) =
        Roads.inputShift U' z := by
      funext q
      simp [Roads.inputShift, Roads.privateShift, Shape.shift_apply]
    rw [h2]
    exact h1
  have hYM := YM_eq hPF p hp hMoment hAtom hμ π L φ D M hDM U' Ψ hΨ hΨcov R z hz
  have hexc' : ∀ᵐ q ∂μQ, ∀ (m : ℤ) (w : AnyWalk), blockWalk π L φ m (Ψ q) = some w →
      AnyWalk.excess f.h n (Ψ q).1 w = π.value * blockPrice π L φ m (Ψ q) + psi π L φ (m + 1) (Ψ q)
        -
        psi π L φ m (Ψ q) :=
    hΨ.quasiMeasurePreserving.ae (ae_excess_eq π L φ hexc)
  have hdec : ∀ᵐ q ∂μQ, forwardExcess f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0)
      (cutParameter (R.rule q) 1) = π.value * ∑ m ∈ Finset.range M, blockPrice π L φ (m : ℤ) (Ψ q) +
        Y0 q - Y0 (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) := by
    filter_upwards [hR, hexc', hYM] with q hC hq hy
    have hp := pathwise_decomp π L hL φ D M hDM q.1 (R.rule q) (Ψ q) (hΨ1 q) hC hq
    have hy' : Y0 (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) =
        bdry f.h n D R q 1 (selectedEnd π L φ (M : ℤ) (Ψ q)) - psi π L φ (M : ℤ) (Ψ q) := hy.symm
    rw [hy']
    exact hp
  have hVq : ∀ m : ℤ, Integrable (fun q => blockPrice π L φ m (Ψ q)) μQ := fun m =>
    hΨ.integrable_comp_of_integrable (hV m).2
  have hsumint : Integrable (fun q => π.value * ∑ m ∈ Finset.range M, blockPrice π L φ (m : ℤ) (Ψ
    q)) μQ :=
    (integrable_finsetSum (Finset.range M) fun m _ => hVq (m : ℤ)).const_mul π.value
  have hY0σ : Integrable (fun q : Config × (U'.Index → U'.Sample) =>
      Y0 (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z)) μQ := hσ.integrable_comp_of_integrable hY0
  have hsumY : Integrable (fun q => π.value * ∑ m ∈ Finset.range M, blockPrice π L φ (m : ℤ) (Ψ q)
    + Y0 q)
      μQ := hsumint.add hY0
  rw [integral_congr_ae hdec, integral_sub hsumY hY0σ, integral_add hsumint hY0,
    integral_const_mul, integral_finsetSum (Finset.range M) fun m _ => hVq (m : ℤ)]
  have hσint : ∫ q, Y0 (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ U'.shift z) ∂μQ = ∫ q, Y0 q ∂μQ :=
    AhlbergHoffman.integral_comp_eq hσ hY0.aestronglyMeasurable
  rw [hσint]
  have hmean : ∀ m : ℕ, ∫ q, blockPrice π L φ (m : ℤ) (Ψ q) ∂μQ =
      ∫ x, blockPrice π L φ 0 x ∂ν := by
    intro m
    rw [integral_comp_mp hΨ (hV (m : ℤ)).1.aestronglyMeasurable]
    exact integral_blockPrice_eq hPF p hp hMoment hAtom hμ π L φ (hV 0).1 (m : ℤ)
  simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux
