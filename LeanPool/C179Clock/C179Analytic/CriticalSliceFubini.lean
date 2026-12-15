/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.HighCriticalValuesBorel
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Critical Slice Fubini

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.CriticalSliceFubini
open Set Filter MeasureTheory MeasureTheory.Measure Module RecurrenceCountableAtlas

/-- If the first source coordinate is kept exactly as the first output
coordinate, surjectivity is equivalent to surjectivity of the derivative
in the remaining source variables onto the remaining output variables. -/
private theorem block_surjective_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : (ℝ × E) →L[ℝ] F) :
    Function.Surjective ((ContinuousLinearMap.fst ℝ ℝ E).prod D) ↔
      Function.Surjective (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  constructor
  · intro hs y
    obtain ⟨⟨a,z⟩,h⟩ := hs (0,y)
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    exact ⟨z,congrArg Prod.snd h⟩
  · intro hs y
    obtain ⟨z,hz⟩ := hs (y.2-D (y.1,0))
    refine ⟨(y.1,z),Prod.ext rfl ?_⟩
    change D (y.1,z) = y.2
    change D (0,z) = y.2-D (y.1,0) at hz
    have hex : (y.1,z) = (y.1,0) + (0,z) := by simp
    rw [hex,map_add,hz,add_sub_cancel]

private theorem deriv_surjective_slice_iff {m k} {W : Set (ℝ × Coord m)}
    {G : (ℝ × Coord m) → Coord k} (hG : AnalyticOnNhd ℝ G W)
    {a : ℝ} {z : Coord m} (hz : (a, z) ∈ W) :
    Function.Surjective (fderiv ℝ (fun w => (w.1,G w)) (a,z)) ↔
      Function.Surjective (fderiv ℝ (fun u => G (a,u)) z) := by
  let D := fderiv ℝ G (a,z)
  have hD := (hG (a,z) hz).differentiableAt.hasFDerivAt
  have h₁ : fderiv ℝ (fun w => (w.1,G w)) (a,z) = (ContinuousLinearMap.fst ℝ ℝ (Coord m)).prod D :=
    (hasFDerivAt_fst.prodMk hD).fderiv
  have h₂ : fderiv ℝ (fun u => G (a,u)) z = D.comp (ContinuousLinearMap.inr ℝ ℝ (Coord m)) :=
    (hD.comp z (hasFDerivAt_prodMk_right a z)).fderiv
  rw [h₁,h₂]
  exact block_surjective_iff D

private theorem product_chart_critical_measurable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {W : Set E} {G : E → F} (hw : IsOpen W) (hg : AnalyticOnNhd ℝ G W) :
    MeasurableSet (G '' {z ∈ W | ¬ Function.Surjective (fderiv ℝ G z)}) := by
  let k := finrank ℝ F
  have hsur : IsOpen {L : E →L[ℝ] F | Function.Surjective L} := by
    have he : {L : E →L[ℝ] F | Function.Surjective L} = {L | (k : Cardinal) ≤ L.toLinearMap.rank}
      := by
      ext L
      change Function.Surjective L ↔ (k : Cardinal) ≤ Module.rank ℝ (LinearMap.range L.toLinearMap)
      rw [← Module.finrank_eq_rank, Nat.cast_le]
      constructor
      · intro h
        rw [LinearMap.range_eq_top.mpr h, finrank_top]
      · intro h
        apply LinearMap.range_eq_top.mp
        exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)
    rw [he]
    exact isOpen_setOfPred_nat_le_rank k
  let V := W ∩ (fderiv ℝ G) ⁻¹' {L : E →L[ℝ] F | Function.Surjective L}
  have hV : IsOpen V := hg.fderiv.continuousOn.isOpen_inter_preimage hw hsur
  let C := {z ∈ W | ¬ Function.Surjective (fderiv ℝ G z)}
  have hlc : IsLocallyClosed C := by
    refine ⟨W,Vᶜ,hw,hV.isClosed_compl,?_⟩
    ext x
    change (_ ∧ _) ↔ _ ∧ ¬ (_ ∧ _)
    tauto
  let : LocallyCompactSpace C := hlc.locallyCompactSpace
  have hc : IsSigmaCompact C := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,he⟩ := hc.image_of_continuousOn (hg.continuousOn.mono (fun _ hx => hx.1))
  rw [← he]
  exact MeasurableSet.iUnion (fun n => (hK n).measurableSet)

/-- On a true first-coordinate pivot chart H(a,z)=(a,G(a,z)), the section
of its critical-value image equals the critical-value image for the
lower-dimensional fixed-a map. The equality is setwise for every a, not
just an almost-everywhere dimension assertion. -/
theorem pivot_critical_image_slice {m k} {W : Set (ℝ × Coord m)}
    (G : (ℝ × Coord m) → Coord k) (hG : AnalyticOnNhd ℝ G W) (a : ℝ) :
    let H := fun w : ℝ × Coord m => (w.1,G w)
    Prod.mk a ⁻¹' (H '' {w ∈ W | ¬ Function.Surjective (fderiv ℝ H w)}) =
      (fun z => G (a,z)) '' {z | (a,z) ∈ W ∧ ¬ Function.Surjective (fderiv ℝ (fun y => G (a,y)) z)}
        := by
  intro H
  ext y
  constructor
  · rintro ⟨⟨b,z⟩,⟨hw,hc⟩,he⟩
    have hb : b = a := congrArg Prod.fst he
    subst b
    exact ⟨z,⟨hw,fun hs => hc ((deriv_surjective_slice_iff hG hw).mpr hs)⟩,congrArg Prod.snd he⟩
  · rintro ⟨z,⟨hw,hc⟩,he⟩
    exact ⟨(a,z),⟨hw,fun hs => hc ((deriv_surjective_slice_iff hG hw).mp hs)⟩,Prod.ext rfl he⟩

/-- Fubini recurrence for a pivoted host projection: only the genuine
lower-dimensional analytic critical-value problem is an input. Borel
measurability of the joint image is proved, not presumed. -/
theorem pivot_critical_image_null_of_slice_null {m k} {W : Set (ℝ × Coord m)}
    (hW : IsOpen W) (G : (ℝ × Coord m) → Coord k) (hG : AnalyticOnNhd ℝ G W)
    (μ : Measure ℝ) (ν : Measure (Coord k))
    (hnull : ∀ᵐ a ∂μ, ν ((fun z => G (a, z)) '' {z | (a,z) ∈ W ∧
      ¬ Function.Surjective (fderiv ℝ (fun y => G (a,y)) z)}) = 0) :
    let H := fun w : ℝ × Coord m => (w.1,G w)
    μ.prod ν (H '' {w ∈ W | ¬ Function.Surjective (fderiv ℝ H w)}) = 0 := by
  intro H
  have hH : AnalyticOnNhd ℝ H W := fun w hw =>
    ((ContinuousLinearMap.fst ℝ ℝ (Coord m)).analyticAt w).prod (hG w hw)
  apply measure_prod_null_of_ae_null (product_chart_critical_measurable hW hH)
  filter_upwards [hnull] with a ha
  exact (congrArg (fun S : Set (Coord k) => ν S) (pivot_critical_image_slice G hG a)).trans ha

end C179Analytic.CriticalSliceFubini
