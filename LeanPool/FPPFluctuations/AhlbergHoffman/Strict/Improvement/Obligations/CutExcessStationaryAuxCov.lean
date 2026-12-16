/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxCovCopy

/-!
# Translation covariance of the candidate controls, the cut excess and the selected indices (helpers
for
`cutExcess_stationary`)

Source: Part V, Sections 7.1 and 7.3.

For the transformation `AccessFieldIidAux.transform a b z z'` of worlds (measure preserving by
`AccessFieldIidAux.measurePreserving_transform`), which carries the access field of the cell `z` to
that of the cell `z'`
(`AccessFieldIidAux.ae_accessField_transform`), almost surely, for all `δ` at once:

* `ae_candidateControl_transform`: the cut control of the `j`-th candidate wall on a face at `z + δ`
is that at `z' + δ`
  in the transformed world (the candidate walls of `z + δ` are the relabelled candidate walls of `z'
  + δ`, the
  occurrence windows correspond under the reindexing of the occurrences, and the wall bounds by
  `ae_wallBound_tr`);
* `ae_cutExcess_selectedIndex_transform`: hence the cut excess and the selected indices;
* `ae_accessField_transform_all`: the access fields (from
`AccessFieldIidAux.ae_accessField_transform` and the
  dependence of `transform` on `z - z'` only).

No hypothesis beyond those of `AccessFieldIidAux.ae_accessField_transform` is used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux (labelShift)

namespace AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### The cut control under a correspondence of the walls -/

/-- If the walks and marked gauges of the wall `labelShift Δ₁ Δ₂ ℓ'` in `x` correspond to those of
the wall `ℓ'` in `y`,
and the wall bounds correspond, then the cut controls correspond. -/
theorem cutControl_eq_of_corr (π : RoadPair P g n) (S rObs K H : ℕ) (aₙ : ℝ) (Δ₁ Δ₂ : ℤ) (b' : ℤ ×
ℤ)
    (ℓ' : Bool × ℤ) (x y : World π.U (Bool × ℤ)) (W : ℤ × ℤ) (k : ℤ)
    (hc : LinkLawTranslateAux.CopyCorr π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) (gridRoad g n 0 ℓ')
    x y k
      (longShift ℓ'.1 Δ₁ Δ₂) W)
    (hw : ∀ ζ' : ℤ × ℤ, wallBound π S rObs (ζ' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x =
      wallBound π S rObs ζ' ℓ' y) :
    cutControl π S rObs K H aₙ (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x =
      cutControl π S rObs K H aₙ b' ℓ' y := by
  have hA : (⨆ ζ ∈ chebyshevBall (b' + (Δ₁, Δ₂)) (4 * K),
        ENNReal.ofReal (wallBound π S rObs ζ (labelShift Δ₁ Δ₂ ℓ') x)) =
      ⨆ ζ' ∈ chebyshevBall b' (4 * K), ENNReal.ofReal (wallBound π S rObs ζ' ℓ' y) := by
    rw [iSup_mem_shift (S' := chebyshevBall b' (4 * K)) ((Δ₁, Δ₂) : ℤ × ℤ)
      (mem_chebyshevBall_add_iff b' Δ₁ Δ₂ (4 * K))]
    refine iSup_congr fun ζ' => iSup_congr fun _ => ?_
    rw [hw ζ']
  have hl : longitudinal (labelShift Δ₁ Δ₂ ℓ').1 (b' + (Δ₁, Δ₂)) =
      longitudinal ℓ'.1 b' + longShift ℓ'.1 Δ₁ Δ₂ := longitudinal_add ℓ'.1 b' Δ₁ Δ₂
  have hWin : ∀ u : ℝ, u ∈ occurrenceWindow π H (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x ↔
      u - (k : ℝ) ∈ occurrenceWindow π H b' ℓ' y := by
    intro u
    have h1 := hc.walk.2 (u - (k : ℝ))
    rw [sub_add_cancel] at h1
    unfold occurrenceWindow
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [h1, hl]
    push_cast
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hB : (⨆ u ∈ occurrenceWindow π H (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x,
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) x u|) =
      ⨆ u ∈ occurrenceWindow π H b' ℓ' y, ENNReal.ofReal |gaugeAt π (gridRoad g n 0 ℓ') y u| := by
    rw [iSup_mem_shift (S' := occurrenceWindow π H b' ℓ' y) (k : ℝ) hWin]
    refine iSup_congr fun u => iSup_congr fun _ => ?_
    rw [LinkLawTranslateAux.gaugeAt_corr hc]
  have hC : (⨆ u ∈ occurrenceWindow π H (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x,
        ⨆ u' ∈ occurrenceWindow π H (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x,
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (labelShift Δ₁ Δ₂ ℓ')) x)
        u u'|) =
      ⨆ u ∈ occurrenceWindow π H b' ℓ' y, ⨆ u' ∈ occurrenceWindow π H b' ℓ' y,
        ENNReal.ofReal |signedExcess f.h n y.1 (copyWalk π (gridRoad g n 0 ℓ') y) u u'| := by
    rw [iSup_mem_shift (S' := occurrenceWindow π H b' ℓ' y) (k : ℝ) hWin]
    refine iSup_congr fun u => iSup_congr fun _ => ?_
    rw [iSup_mem_shift (S' := occurrenceWindow π H b' ℓ' y) (k : ℝ) hWin]
    refine iSup_congr fun v => iSup_congr fun _ => ?_
    rw [hc.walk.signedExcess_eq, ← hc.weights]
  unfold cutControl
  rw [hA, hB, hC]

/-- Almost surely the cut control of the wall `labelShift Δ₁ Δ₂ ℓ'` at the corner `b' + (Δ₁, Δ₂)` is
the cut control of
the wall `ℓ'` at `b'` in the transformed world. -/
theorem ae_cutControl_tr
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S rObs K H : ℕ) (aₙ : ℝ) (Δ₁ Δ₂ : ℤ) (b' : ℤ × ℤ) (ℓ' : Bool × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cutControl π S rObs K H aₙ (b' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x =
        cutControl π S rObs K H aₙ b' ℓ' (tr a b Δ₁ Δ₂ π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hwall : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ ζ' : ℤ × ℤ,
      wallBound π S rObs (ζ' + (Δ₁, Δ₂)) (labelShift Δ₁ Δ₂ ℓ') x =
        wallBound π S rObs ζ' ℓ' (tr a b Δ₁ Δ₂ π.U x) :=
    ae_all_iff.2 fun ζ' => ae_wallBound_tr F hPF p hp hMoment hAtom hμ π ha hb S rObs Δ₁ Δ₂ ζ' ℓ'
  filter_upwards [ae_copyCorr_tr F hPF p hp hMoment hAtom hμ π ha hb Δ₁ Δ₂ ℓ', hwall] with x hx hw
  obtain ⟨k, hk⟩ := hx
  exact cutControl_eq_of_corr π S rObs K H aₙ Δ₁ Δ₂ b' ℓ' x _ _ k hk hw

/-! ### The candidate controls, the cut excess and the selected indices -/

/-- Almost surely the cut control of the `j`-th candidate wall on a face at `z + δ` is that at `z' +
δ` in the
transformed world, for all `δ`, faces and `j` at once. -/
theorem ae_candidateControl_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (ap : AccessParams) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ δ : ℤ × ℤ, ∀ face : Face, ∀ j : ℕ,
      candidateControl π ap (z + δ) face x j =
        candidateControl π ap (z' + δ) face (AccessFieldIidAux.transform a b z z' π.U x) j := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hface : Countable Face := by
    refine Function.Injective.countable (f := fun face : Face => match face with
      | .plusXi₁ => (0 : ℕ) | .minusXi₁ => 1 | .plusXi₂ => 2 | .minusXi₂ => 3) ?_
    intro f₁ f₂ h
    cases f₁ <;> cases f₂ <;> simp_all
  refine ae_all_iff.2 fun δ => ae_all_iff.2 fun face => ae_all_iff.2 fun j => ?_
  filter_upwards [ae_cutControl_tr F hPF p hp hMoment hAtom hμ π ha hb ap.S ap.rObs ap.K ap.H ap.aₙ
    (z.1 - z'.1) (z.2 - z'.2) (z' + δ) (candidateWall (z' + δ) face j)] with x hx
  have e : z + δ = (z' + δ) + (z.1 - z'.1, z.2 - z'.2) :=
    Prod.ext (by simp; ring) (by simp; ring)
  unfold candidateControl
  rw [e, candidateWall_add]
  exact hx

/-- Almost surely the cut excess and the selected indices at `z + δ` are those at `z' + δ` in the
transformed world.
-/
theorem ae_cutExcess_selectedIndex_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (ap : AccessParams) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ δ : ℤ × ℤ,
      cutExcess π ap (z + δ) x = cutExcess π ap (z' + δ) (AccessFieldIidAux.transform a b z z' π.U
      x) ∧
      ∀ face : Face, selectedIndex π ap (z + δ) face x =
        selectedIndex π ap (z' + δ) face (AccessFieldIidAux.transform a b z z' π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [ae_candidateControl_transform F hPF p hp hMoment hAtom hμ π ha hb ap z z']
    with x hx δ
  have hfun : ∀ face : Face, candidateControl π ap (z + δ) face x =
      candidateControl π ap (z' + δ) face (AccessFieldIidAux.transform a b z z' π.U x) :=
    fun face => funext (hx δ face)
  refine ⟨?_, fun face => ?_⟩
  · unfold cutExcess
    simp only [hfun]
  · unfold selectedIndex
    simp only [hfun]

theorem transform_add_right (a b z z' δ : ℤ × ℤ) (U : PrivateField) :
    AccessFieldIidAux.transform a b (z + δ) (z' + δ) U = AccessFieldIidAux.transform a b z z' U :=
    by
  funext x
  simp only [AccessFieldIidAux.transform, AccessFieldIidAux.shiftVec, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub]

/-- Almost surely the access fields at `z + δ` are those at `z' + δ` in the transformed world, for
all `δ` at once.
-/
theorem ae_accessField_transform_all
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (ap : AccessParams) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ δ : ℤ × ℤ,
      accessField π ap.S ap.rObs (z + δ) x =
        accessField π ap.S ap.rObs (z' + δ) (AccessFieldIidAux.transform a b z z' π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  refine ae_all_iff.2 fun δ => ?_
  have h := AccessFieldIidAux.ae_accessField_transform F hPF p hp hMoment hAtom hμ π ha hb
    ap.S ap.rObs (z + δ) (z' + δ)
  rwa [transform_add_right] at h

end AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux
