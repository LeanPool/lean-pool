/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferDecompositionAux

/-!
# Helpers for `offerDecomposition`: from the pointwise bound to the lower integral

Source: Part V, Section 9.3. For an alternative `offer m c` with `pairEnds L m c = (t, u)`: at a
master world `x`
at which the four nodes exist with their facts, `G` agrees near the two ends and the links on the
rows are finite,
`|offerCost - ∑ X_j^* / β| ≤ β⁻¹ (36 L + 4) (UP + UO)` where `UP`, `UO` are the majorants of
`costBounds` read in
the primary and the alternative completion (`pointwise_x`). Integrating through the measure
preserving completion maps
(`completionWorld_law`) gives the bound on the lower integral (`decomp_integral`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferDecompositionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n)

/-- The pointwise bound on the error at a master world `x` with all the good events. -/
theorem pointwise_x (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 1 ≤ L) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) (t u : ℤ) (hpe : pairEnds L m c = (t, u)) (hu0 : t + 2 ≤ u)
    (hu : u - t ≤ 36 * L) (hβ : 0 < π.value) (gt wt gu wu gl wl gk wk : ℤ)
    (hnt : NodeFacts π φ t (completionWorld π L .primary x) gt wt)
    (hnu : NodeFacts π φ u (completionWorld π L .primary x) gu wu)
    (hnl : NodeFacts π φ (t + 1) (completionWorld π L (.offer m c) x) gl wl)
    (hnk : NodeFacts π φ (u - 1) (completionWorld π L (.offer m c) x) gk wk)
    (ha1 : Agree π (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) (t : ℝ)
      (longShift π L (.offer m c) t x))
    (ha2 : Agree π (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) (u : ℝ)
      (longShift π L (.offer m c) u x))
    (UP UO : ℝ≥0∞)
    (hP : Majorant π (completionWorld π L .primary x) (winSet g n φ t u) (winLo t (10 * L))
      (winHi u (10 * L)) UP)
    (hO : Majorant π (completionWorld π L (.offer m c) x) (winSet g n φ t u) (winLo t (10 * L))
      (winHi u (10 * L)) UO)
    (hlinks : ∀ j ∈ Finset.Ico (t + 1) (u - 1),
      link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x) ≠ ⊤ ∧
      link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x) ≠ ⊥) :
    ENNReal.ofReal
        |offerCost π L φ m c x -
          (∑ j ∈ Finset.Ico (t + 1) (u - 1),
            (link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)).toReal) /
              π.value| ≤
      ENNReal.ofReal π.value⁻¹ * (((36 * L + 4 : ℕ) : ℝ≥0∞) * (UP + UO)) := by
  have hnt' : primaryNode π L φ t x = some (gt, wt) := hnt.1
  have hnu' : primaryNode π L φ u x = some (gu, wu) := hnu.1
  have hnl' : offerNode π L φ m c (t + 1) x = some (gl, wl) := hnl.1
  have hnk' : offerNode π L φ m c (u - 1) x = some (gk, wk) := hnk.1
  have hsub := offerCost_sub π L φ m c x t u hpe gt wt gu wu gl wl gk wk hnt' hnu' hnl' hnk' hlinks
  have hb := pointwise_bound φ hφ0 hφ1 L hL t u hu0 hu _ _ _ _ gt wt gu wu gl wl gk wk hnt hnu hnl
    hnk ha1 ha2
    UP UO hP hO
  rw [hsub, abs_div, abs_of_pos hβ, div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  exact mul_le_mul_right hb _

/-- The bound on the lower integral of the error of the offer decomposition, from the almost sure
facts transferred
through the measure preserving completion maps (`completionWorld_law`). -/
theorem decomp_integral (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (L : ℕ) (hL : 10 ≤ L) (m : ℤ) (c : Fin
4)
    (t u : ℤ) (hpe : pairEnds L m c = (t, u)) (hu0 : t + 2 ≤ u) (hu : u - t ≤ 36 * L)
    (hβ : 0 < π.value) (C : ℝ) (hC : 0 ≤ C)
    (hmpP : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ)))
    (hmpO : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L (.offer m c)) (worldLaw P π.U BlockLabel)
        (worldLaw P π.U (Bool × ℤ)))
    (hnode : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ j : ℤ, ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), ∃ kA kB, NodeFacts π φ j y kA kB)
    (hag : letI := worldMeasurableSpace π.U BlockLabel
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
        Agree π (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) (t : ℝ)
          (longShift π L (.offer m c) t x) ∧
        Agree π (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) (u : ℝ)
          (longShift π L (.offer m c) u x))
    (hlt : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ j : ℤ, ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), link π φ j (offerRowIndex t j) y < ⊤)
    (hbot : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ j : ℤ, ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)), link π φ j (offerRowIndex t j) y ≠ ⊥)
    (U : World π.U (Bool × ℤ) → ℝ≥0∞)
    (hUm : @Measurable _ _ (worldMeasurableSpace π.U (Bool × ℤ)) _ U)
    (hU : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
        Majorant π y (winSet g n φ t u) (winLo t (10 * L)) (winHi u (10 * L)) (U y))
    (hUint : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∫⁻ y, U y ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C * π.value)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∫⁻ x, ENNReal.ofReal
        |offerCost π L φ m c x -
          (∑ j ∈ Finset.Ico (t + 1) (u - 1),
            (link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)).toReal) / π.value|
      ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal (((36 * L + 4 : ℕ) : ℝ) * (2 * C)) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hL1 : 1 ≤ L := by omega
  have hae : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      ENNReal.ofReal
        |offerCost π L φ m c x -
          (∑ j ∈ Finset.Ico (t + 1) (u - 1),
            (link π φ j (offerRowIndex t j) (completionWorld π L (.offer m c) x)).toReal) / π.value|
            ≤
      ENNReal.ofReal π.value⁻¹ * (((36 * L + 4 : ℕ) : ℝ≥0∞) *
        (U (completionWorld π L .primary x) + U (completionWorld π L (.offer m c) x))) := by
    have h1 := hmpP.quasiMeasurePreserving.ae (hnode t)
    have h2 := hmpP.quasiMeasurePreserving.ae (hnode u)
    have h3 := hmpO.quasiMeasurePreserving.ae (hnode (t + 1))
    have h4 := hmpO.quasiMeasurePreserving.ae (hnode (u - 1))
    have h5 := hmpP.quasiMeasurePreserving.ae hU
    have h6 := hmpO.quasiMeasurePreserving.ae hU
    have h7 := hmpO.quasiMeasurePreserving.ae
      (ae_all_iff.2 fun j => (hlt j).and (hbot j))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, hag] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8
    obtain ⟨gt, wt, hnt⟩ := hx1
    obtain ⟨gu, wu, hnu⟩ := hx2
    obtain ⟨gl, wl, hnl⟩ := hx3
    obtain ⟨gk, wk, hnk⟩ := hx4
    exact pointwise_x π φ hφ0 hφ1 L hL1 m c x t u hpe hu0 hu hβ gt wt gu wu gl wl gk wk
      hnt hnu hnl hnk
      hx8.1 hx8.2 _ _ hx5 hx6 (fun j _ => ⟨(hx7 j).1.ne, (hx7 j).2⟩)
  have hmeasP : Measurable fun x => U (completionWorld π L .primary x) := hUm.comp hmpP.measurable
  have hkM : ENNReal.ofReal π.value⁻¹ * ((36 * L + 4 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal π.value⁻¹ * ((36 * L + 4 : ℕ) : ℝ≥0∞)) *
          (U (completionWorld π L .primary x) + U (completionWorld π L (.offer m c) x)) ∂(worldLaw P
          π.U BlockLabel) := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        rw [mul_assoc]
        exact hx
    _ = (ENNReal.ofReal π.value⁻¹ * ((36 * L + 4 : ℕ) : ℝ≥0∞)) *
          (∫⁻ x, U (completionWorld π L .primary x) ∂(worldLaw P π.U BlockLabel) +
            ∫⁻ x, U (completionWorld π L (.offer m c) x) ∂(worldLaw P π.U BlockLabel)) := by
        rw [lintegral_const_mul' _ _ hkM, lintegral_add_left hmeasP]
    _ = (ENNReal.ofReal π.value⁻¹ * ((36 * L + 4 : ℕ) : ℝ≥0∞)) *
          (∫⁻ y, U y ∂(worldLaw P π.U (Bool × ℤ)) + ∫⁻ y, U y ∂(worldLaw P π.U (Bool × ℤ))) := by
        rw [hmpP.lintegral_comp hUm, hmpO.lintegral_comp hUm]
    _ ≤ (ENNReal.ofReal π.value⁻¹ * ((36 * L + 4 : ℕ) : ℝ≥0∞)) *
          (ENNReal.ofReal (C * π.value) + ENNReal.ofReal (C * π.value)) := by gcongr
    _ = ENNReal.ofReal (((36 * L + 4 : ℕ) : ℝ) * (2 * C)) := by
        have hCβ : 0 ≤ C * π.value := mul_nonneg hC hβ.le
        rw [← ENNReal.ofReal_add hCβ hCβ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (inv_nonneg.2 hβ.le),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

end AhlbergHoffman.Strict.Improvement.OfferDecompositionAux
