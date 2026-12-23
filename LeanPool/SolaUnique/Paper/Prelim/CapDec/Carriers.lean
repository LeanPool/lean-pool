/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split

/-! # Cap Dec: Carriers -/

public section

open MeasureTheory Set

namespace PLaplace.Paper.cap_dec

variable {X : Type*} [MeasurableSpace X]

/-- A weight in the unit interval can only decrease a positive measure. -/
theorem withDensity_unitInterval_le (μ : Measure X) (d : X → Icc (0 : ℝ) 1) :
    μ.withDensity (fun x => ENNReal.ofReal (d x : ℝ)) ≤ μ := by
  calc
    _ ≤ μ.withDensity (fun _ => 1) :=
      withDensity_mono (Filter.Eventually.of_forall fun x => by
        simpa using ENNReal.ofReal_le_ofReal (d x).property.2)
    _ = μ := withDensity_one

/-- Multiplication of a finite positive measure by a weight valued in `[0, 1]`. -/
@[expose] noncomputable def weightMeasure (d : X → Icc (0 : ℝ) 1) (μ : FiniteMeasure X) :
    FiniteMeasure X :=
  ⟨(μ : Measure X).withDensity (fun x => ENNReal.ofReal (d x : ℝ)),
    isFiniteMeasure_of_le (μ : Measure X) (withDensity_unitInterval_le (μ : Measure X) d)⟩

/-- Multiplication of a signed measure by a weight valued in `[0, 1]`, using the difference of
the weighted Jordan parts. -/
@[expose] noncomputable def weightSigned (d : X → Icc (0 : ℝ) 1) (μ : SignedMeasure X) :
    SignedMeasure X :=
  let μp : FiniteMeasure X := ⟨μ.toJordanDecomposition.posPart, inferInstance⟩
  let μm : FiniteMeasure X := ⟨μ.toJordanDecomposition.negPart, inferInstance⟩
  (weightMeasure d μp : Measure X).toSignedMeasure -
    (weightMeasure d μm : Measure X).toSignedMeasure

private theorem toJordanDecomposition_restrict (μ : SignedMeasure X) {E : Set X}
    (hE : MeasurableSet E) :
    SignedMeasure.toJordanDecomposition (μ.restrict E) =
      ⟨μ.toJordanDecomposition.posPart.restrict E, μ.toJordanDecomposition.negPart.restrict E,
        μ.toJordanDecomposition.mutuallySingular.mono Measure.restrict_le_self
          Measure.restrict_le_self⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  nth_rw 1 [← μ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hE, VectorMeasure.restrict_toSignedMeasure hE]
  rfl

private theorem restrict_eq_self_of_compl_null {μ : Measure X} {E : Set X}
    (h : μ Eᶜ = 0) : μ.restrict E = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h)

private theorem split_restrict {μ μd : SignedMeasure X} {μp μm : Measure X}
    [IsFiniteMeasure μp] [IsFiniteMeasure μm] {E : Set X} (hE : MeasurableSet E)
    (hμ : μ = μd + μp.toSignedMeasure - μm.toSignedMeasure)
    (hd : μd.totalVariation E = 0) (hp : μp Eᶜ = 0) (hm : μm Eᶜ = 0) :
    μ.restrict E = μp.toSignedMeasure - μm.toSignedMeasure ∧ μ.restrict Eᶜ = μd := by
  have hd0 : μd.restrict E = 0 := by
    refine VectorMeasure.ext fun T hT => ?_
    rw [VectorMeasure.restrict_apply _ hE hT, zero_apply]
    exact μd.null_of_totalVariation_zero (measure_mono_null inter_subset_right hd)
  have hc : μ.restrict E = μp.toSignedMeasure - μm.toSignedMeasure := by
    rw [hμ, VectorMeasure.restrict_sub, VectorMeasure.restrict_add, hd0, zero_add,
      VectorMeasure.restrict_toSignedMeasure hE, VectorMeasure.restrict_toSignedMeasure hE,
      Measure.toSignedMeasure_congr (restrict_eq_self_of_compl_null hp),
      Measure.toSignedMeasure_congr (restrict_eq_self_of_compl_null hm)]
  refine ⟨hc, add_left_cancel (a := μ.restrict E) ?_⟩
  rw [VectorMeasure.restrict_add_restrict_compl hE, hc, hμ]
  abel

private theorem weightMeasure_le (d : X → Icc (0 : ℝ) 1) (μ : FiniteMeasure X) :
    (weightMeasure d μ : Measure X) ≤ (μ : Measure X) :=
  withDensity_unitInterval_le (μ : Measure X) d

private theorem weightSigned_totalVariation_le (d : X → Icc (0 : ℝ) 1) (μ : SignedMeasure X) :
    (weightSigned d μ).totalVariation ≤ μ.totalVariation := by
  let μp : FiniteMeasure X := ⟨μ.toJordanDecomposition.posPart, inferInstance⟩
  let μm : FiniteMeasure X := ⟨μ.toJordanDecomposition.negPart, inferInstance⟩
  let j : JordanDecomposition X :=
    ⟨weightMeasure d μp, weightMeasure d μm,
      μ.toJordanDecomposition.mutuallySingular.mono
        (weightMeasure_le d μp) (weightMeasure_le d μm)⟩
  change j.toSignedMeasure.totalVariation ≤ μ.totalVariation
  rw [SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  exact add_le_add (weightMeasure_le d μp) (weightMeasure_le d μm)

private theorem weightSigned_split (d : X → Icc (0 : ℝ) 1) {μ μd : SignedMeasure X}
    {μp μm : FiniteMeasure X}
    (hpos : μ.toJordanDecomposition.posPart =
      μd.toJordanDecomposition.posPart + (μp : Measure X))
    (hneg : μ.toJordanDecomposition.negPart =
      μd.toJordanDecomposition.negPart + (μm : Measure X)) :
    weightSigned d μ = weightSigned d μd + (weightMeasure d μp : Measure X).toSignedMeasure -
      (weightMeasure d μm : Measure X).toSignedMeasure := by
  let f : X → ENNReal := fun x => ENNReal.ofReal (d x : ℝ)
  let (ν : Measure X) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_of_le ν (withDensity_unitInterval_le ν d)
  change (μ.toJordanDecomposition.posPart.withDensity f).toSignedMeasure -
    (μ.toJordanDecomposition.negPart.withDensity f).toSignedMeasure = _
  have weightSum (ν ξ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
      ((ν + ξ).withDensity f).toSignedMeasure =
        (ν.withDensity f).toSignedMeasure + (ξ.withDensity f).toSignedMeasure :=
    (Measure.toSignedMeasure_congr (withDensity_add_measure ν ξ f)).trans
      (Measure.toSignedMeasure_add _ _)
  rw [Measure.toSignedMeasure_congr (congrArg (fun m : Measure X => m.withDensity f) hpos),
    Measure.toSignedMeasure_congr (congrArg (fun m : Measure X => m.withDensity f) hneg),
    weightSum, weightSum]
  unfold weightSigned
  change _ = (μd.toJordanDecomposition.posPart.withDensity f).toSignedMeasure -
    (μd.toJordanDecomposition.negPart.withDensity f).toSignedMeasure +
      ((μp : Measure X).withDensity f).toSignedMeasure -
      ((μm : Measure X).withDensity f).toSignedMeasure
  abel

/-- `cap-dec#carriers`. The Jordan parts add
across the capacitary split, four disjoint Borel sets carry its signed pieces, and every Borel
weight in `[0, 1]` multiplies each component of the split. -/
theorem carriers {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (_hpn : p < n)
    (μ μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm) :
    μ.toJordanDecomposition.posPart = μd.toJordanDecomposition.posPart + (μp : Measure _) ∧
    μ.toJordanDecomposition.negPart = μd.toJordanDecomposition.negPart + (μm : Measure _) ∧
    (∃ C : Fin 4 → Set ↥(P.carrier Ω),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      IsPolar p (Subtype.val '' C 2) ∧ IsPolar p (Subtype.val '' C 3) ∧
      μd.toJordanDecomposition.posPart.toSignedMeasure = μ.restrict (C 0) ∧
      μd.toJordanDecomposition.negPart.toSignedMeasure = -μ.restrict (C 1) ∧
      (μp : Measure _).toSignedMeasure = μ.restrict (C 2) ∧
      (μm : Measure _).toSignedMeasure = -μ.restrict (C 3)) ∧
    (∀ (d : ↥(P.carrier Ω) → Icc (0 : ℝ) 1), Measurable d →
      ∀ (νd : SignedMeasure ↥(P.carrier Ω)) (νp νm : FiniteMeasure ↥(P.carrier Ω)),
        IsCapacitaryDecomposition p P Ω hΩb (weightSigned d μ) νd νp νm ↔
          νd = weightSigned d μd ∧ νp = weightMeasure d μp ∧ νm = weightMeasure d μm) := by
  classical
  have hp₁ : 1 < p := (by norm_num : (1 : ℝ) < 2).trans hp
  obtain ⟨hμ, hdiff, hsing, ⟨A, hA, hApol, hAp⟩, ⟨B, hB, hBpol, hBm⟩⟩ := hdec
  let E := A ∪ B
  have hE : MeasurableSet E := hA.union hB
  have hPolarUnion (S T : Set ↥(P.carrier Ω)) (hS : IsPolar p (Subtype.val '' S))
      (hT : IsPolar p (Subtype.val '' T)) : IsPolar p (Subtype.val '' (S ∪ T)) := by
    rw [image_union]
    exact isPolar_union hp₁ hS hT
  have hEpol : IsPolar p (Subtype.val '' E) := hPolarUnion A B hApol hBpol
  obtain ⟨hc, hd⟩ := split_restrict hE hμ (hdiff E hE hEpol)
    (measure_mono_null (compl_subset_compl.mpr subset_union_left) hAp)
    (measure_mono_null (compl_subset_compl.mpr subset_union_right) hBm)
  let j := μ.toJordanDecomposition
  have hJd := toJordanDecomposition_restrict μ hE.compl
  rw [hd] at hJd
  let jc : JordanDecomposition ↥(P.carrier Ω) := ⟨μp, μm, hsing⟩
  have hJc : SignedMeasure.toJordanDecomposition (μ.restrict E) = jc :=
    SignedMeasure.toJordanDecomposition_eq hc
  have hdp : μd.toJordanDecomposition.posPart = j.posPart.restrict Eᶜ :=
    congrArg JordanDecomposition.posPart hJd
  have hdm : μd.toJordanDecomposition.negPart = j.negPart.restrict Eᶜ :=
    congrArg JordanDecomposition.negPart hJd
  have hcp : (μp : Measure _) = j.posPart.restrict E :=
    congrArg JordanDecomposition.posPart (hJc.symm.trans (toJordanDecomposition_restrict μ hE))
  have hcm : (μm : Measure _) = j.negPart.restrict E :=
    congrArg JordanDecomposition.negPart (hJc.symm.trans (toJordanDecomposition_restrict μ hE))
  have hpos : j.posPart = μd.toJordanDecomposition.posPart + (μp : Measure _) := by
    rw [hdp, hcp, Measure.restrict_compl_add_restrict hE]
  have hneg : j.negPart = μd.toJordanDecomposition.negPart + (μm : Measure _) := by
    rw [hdm, hcm, Measure.restrict_compl_add_restrict hE]
  refine ⟨hpos, hneg, ?_, ?_⟩
  · -- The singularity of the Jordan parts supplies a Borel Hahn partition.
    obtain ⟨H, hH, hHp, hHm⟩ := j.mutuallySingular
    have hSigned : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
      μ.toSignedMeasure_toJordanDecomposition.symm
    have hPosRestrict : j.posPart.toSignedMeasure = μ.restrict Hᶜ := by
      conv_rhs => rw [hSigned]
      rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_toSignedMeasure hH.compl,
        VectorMeasure.restrict_toSignedMeasure hH.compl,
        Measure.toSignedMeasure_congr (restrict_eq_self_of_compl_null
          (by simpa only [compl_compl] using hHp)),
        Measure.toSignedMeasure_congr (Measure.restrict_eq_zero.mpr hHm),
        Measure.toSignedMeasure_zero, sub_zero]
    have hNegRestrict : j.negPart.toSignedMeasure = -μ.restrict H := by
      conv_rhs => rw [hSigned]
      rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_toSignedMeasure hH,
        VectorMeasure.restrict_toSignedMeasure hH,
        Measure.toSignedMeasure_congr (Measure.restrict_eq_zero.mpr hHp),
        Measure.toSignedMeasure_congr (restrict_eq_self_of_compl_null hHm),
        Measure.toSignedMeasure_zero, zero_sub, neg_neg]
    let C : Fin 4 → Set ↥(P.carrier Ω) := ![Eᶜ ∩ Hᶜ, Eᶜ ∩ H, E ∩ Hᶜ, E ∩ H]
    refine ⟨C, ?_, ?_, isPolar_mono (image_mono inter_subset_left) hEpol,
      isPolar_mono (image_mono inter_subset_left) hEpol, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      exacts [hE.compl.inter hH.compl, hE.compl.inter hH, hE.inter hH.compl, hE.inter hH]
    · intro i k hik
      refine Set.disjoint_left.mpr fun x hxi hxk => ?_
      fin_cases i <;> fin_cases k
      all_goals
        first
        | exact hik rfl
        | simp [C] at hxi hxk
          tauto
    · change _ = μ.restrict (Eᶜ ∩ Hᶜ)
      rw [Measure.toSignedMeasure_congr hdp, ← VectorMeasure.restrict_toSignedMeasure hE.compl,
        hPosRestrict, VectorMeasure.restrict_restrict μ hE.compl hH.compl]
    · change _ = -μ.restrict (Eᶜ ∩ H)
      rw [Measure.toSignedMeasure_congr hdm, ← VectorMeasure.restrict_toSignedMeasure hE.compl,
        hNegRestrict, VectorMeasure.restrict_neg, VectorMeasure.restrict_restrict μ hE.compl hH]
    · change _ = μ.restrict (E ∩ Hᶜ)
      rw [Measure.toSignedMeasure_congr hcp, ← VectorMeasure.restrict_toSignedMeasure hE,
        hPosRestrict, VectorMeasure.restrict_restrict μ hE hH.compl]
    · change _ = -μ.restrict (E ∩ H)
      rw [Measure.toSignedMeasure_congr hcm, ← VectorMeasure.restrict_toSignedMeasure hE,
        hNegRestrict, VectorMeasure.restrict_neg, VectorMeasure.restrict_restrict μ hE hH]
  · intro d _ νd νp νm
    have hWeighted : IsCapacitaryDecomposition p P Ω hΩb (weightSigned d μ)
        (weightSigned d μd) (weightMeasure d μp) (weightMeasure d μm) := by
      refine ⟨weightSigned_split d hpos hneg, ?_,
        hsing.mono (weightMeasure_le d μp) (weightMeasure_le d μm), ?_, ?_⟩
      · intro S hS hSpol
        exact (weightSigned_totalVariation_le d μd).absolutelyContinuous (hdiff S hS hSpol)
      · exact ⟨A, hA, hApol, (weightMeasure_le d μp).absolutelyContinuous hAp⟩
      · exact ⟨B, hB, hBpol, (weightMeasure_le d μm).absolutelyContinuous hBm⟩
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨h1', h2', h3', h4', h5'⟩ := hWeighted
      exact DMOP.DD1_unique_split (fun S : Set ↥(P.carrier Ω) => IsPolar p (Subtype.val '' S))
        hPolarUnion (fun _ _ hST => isPolar_mono (image_mono hST))
        h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    · rintro ⟨rfl, rfl, rfl⟩
      exact hWeighted

end PLaplace.Paper.cap_dec

end
