/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallConditioning
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! # CH measurable strip reversal -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PathLaws.DL

/-- Conditioned-law step for the right-cut transfer left implicit in the proof
of Corwin–Hammond Lemma 5.10 (pp. 34 and 37). Physical reversal exchanges the
closed strips and endpoint data and reflects the literal wall. Use
`ch_bridge_product_measurable_wall_conditioning` to pass through measurable
representatives of the source's conditioning event. -/
theorem ch_measurable_strip_reversal (T : ℝ≥0) (hT : (2 : ℝ) < T)
    (n : ℕ) (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, by linarith⟩ < x 0)
    (hyg : g ⟨T, by linarith, le_rfl⟩ < y 0) :
    let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
    let fR : Icc (0 : ℝ) (T : ℝ) → ℝ :=
      fun t => f ⟨(T : ℝ) - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
    let μ := Measure.pi fun i => (brownianBridgeLaw (show (0 : ℝ) < T by linarith)
      (x i) (y i) standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let ν := Measure.pi fun i => (brownianBridgeLaw (show (0 : ℝ) < T by linarith)
      (y i) (x i) standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let A : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    let AR : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, fR t < p 0 t}
    (cond μ A).map (fun p i => reverseIntervalPath 0 (T : ℝ) (p i)) = cond ν AR := by
  classical
  let h0 : (0 : ℝ) < T := by linarith
  let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
  let r : Icc (0 : ℝ) (T : ℝ) → Icc (0 : ℝ) (T : ℝ) :=
    fun t => ⟨(T : ℝ) - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
  let fR := f ∘ r
  let gR := reverseIntervalPath 0 (T : ℝ) g
  let R := fun p : Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => reverseIntervalPath 0 (T : ℝ) (p i)
  let μ := Measure.pi fun i => (brownianBridgeLaw h0 (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let ν := Measure.pi fun i => (brownianBridgeLaw h0 (y i) (x i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let A : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
  let AR : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, fR t < p 0 t}
  let B : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p 0 t}
  let BR : Set (Fin (n+1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, fR t + δ ≤ p 0 t}
  have hS : IsCompact S := by
    apply IsClosed.isCompact
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  have hr (t : Icc (0 : ℝ) (T : ℝ)) : r (r t) = t := by
    apply Subtype.ext
    simp [r]
  have hrS (t : Icc (0 : ℝ) (T : ℝ)) : r t ∈ S ↔ t ∈ S := by
    change (T - (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ T - t) ↔
      ((t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t)
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hmR : Measurable (reverseIntervalPath 0 (T : ℝ)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ContinuousMap.measurable_eval _
  have hR : Measurable R := Measurable.of_eval fun i => hmR.comp (measurable_pi_apply i)
  have hgR : ∀ t, fR t ≤ gR t := by
    intro t
    simpa only [fR, Function.comp_apply, gR, reverseIntervalPath, ContinuousMap.coe_mk, zero_add,
      r] using hfg (r t)
  have hxR : gR ⟨0, le_rfl, h0.le⟩ < y 0 := by simpa [gR, reverseIntervalPath] using hyg
  have hyR : gR ⟨T, h0.le, le_rfl⟩ < x 0 := by simpa [gR, reverseIntervalPath] using hxg
  -- Each literal event agrees almost surely with its representative under its own bridge product.
  have hforward := ch_bridge_product_measurable_wall_conditioning T h0 n x y hx hy S hS f g hfg hxg
    hyg
  have hback := ch_bridge_product_measurable_wall_conditioning T h0 n y x hy hx S hS fR gR hgR hxR
    hyR
  -- The representatives have exact preimage equality under path reversal.
  have hpre : R ⁻¹' BR = B := by
    ext p
    simp only [mem_preimage, BR, B, mem_ofPred_eq, R, fR, Function.comp_apply,
      reverseIntervalPath, ContinuousMap.coe_mk, zero_add, ← show ∀ t, r t = ⟨(T : ℝ) - t,
        by constructor <;> linarith [t.property.1, t.property.2]⟩ from fun _ => rfl]
    constructor
    · rintro ⟨ho, δ, hd, hw⟩
      refine ⟨?_, δ, hd, ?_⟩
      · intro t ht
        simpa only [hr] using ho (r t) ((hrS t).2 ht)
      · intro t ht
        simpa only [hr] using hw (r t) ((hrS t).2 ht)
    · rintro ⟨ho, δ, hd, hw⟩
      exact ⟨fun t ht => ho (r t) ((hrS t).2 ht), δ, hd,
        fun t ht => hw (r t) ((hrS t).2 ht)⟩
  -- Scalar bridge reversal lifts through the independent product.
  have hprod : μ.map R = ν := by
    rw [Measure.pi_map_pi (fun _ => hmR.aemeasurable)]
    congr 1
    funext i
    simpa only [BridgeOccupationAux.scaledPathLaw_one] using
      map_reverseIntervalPath_brownianBridgeLaw_provider standardWienerPathLaw
        standardWienerPathLaw_isBrownian 1 T h0 (x i) (y i)
  change (cond μ A).map R = cond ν AR
  have hf : cond μ A = cond μ B := hforward.2.2.2.2
  have hb : cond ν AR = cond ν BR := hback.2.2.2.2
  have hm : MeasurableSet BR := hback.1
  rw [hf, hb, ← hpre,
    map_cond_preimage μ R hR BR hm, hprod]

/-- Evaluation step for the right-cut transfer left implicit in the proof of
Corwin–Hammond Lemma 5.10 (pp. 34 and 37). Reversal exchanges the two physical
inner-cut heights row by row. -/
theorem ch_strip_reversal_inner_cuts (T : ℝ≥0) (hT : (2 : ℝ) < T)
    (n : ℕ) (p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∀ i, reverseIntervalPath 0 (T : ℝ) (p i) ⟨1, by linarith, by linarith⟩ =
      p i ⟨(T : ℝ) - 1, by linarith, by linarith⟩) ∧
    (∀ i, reverseIntervalPath 0 (T : ℝ) (p i) ⟨(T : ℝ) - 1, by linarith, by linarith⟩ =
      p i ⟨1, by linarith, by linarith⟩) := by
  constructor <;> intro i <;> simp [reverseIntervalPath]

end PathLaws.DL
