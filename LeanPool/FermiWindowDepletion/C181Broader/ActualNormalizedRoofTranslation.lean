/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ProjectedLawsAndCentroids
public import LeanPool.FermiWindowDepletion.C181Broader.ActualProjectedQuantilesTranslate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.FieldSimp

/-! # Actual Normalized Roof Translation -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

private theorem roofHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure ((Fin d → ℝ) × ℝ)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ))
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) := isAddHaarMeasure_volume_pi
    (Fin d)
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem onto_of_nonzero_probe {d : ℕ} {u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ} (nz : u ≠ 0) :
    Function.Surjective u := by
  obtain ⟨x, hx⟩ : ∃ x, u x≠0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext h)
  intro t
  refine ⟨(t / u x) • x, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hx

private theorem subset_of_equal_restrictions {d : ℕ} {X T : Set ((Fin d → ℝ) × ℝ)}
    (xc : IsCompact X) (tc : IsClosed T) (xv : Convex ℝ X) (xp : 0 < volume X)
    (same : volume.restrict X = volume.restrict T) : X ⊆ T := by
  let := roofHaar d
  have int : (interior X).Nonempty := by
    by_contra no
    have bd := xv.addHaar_frontier (volume : Measure ((Fin d → ℝ) × ℝ))
    rw [frontier, xc.isClosed.closure_eq, not_nonempty_iff_eq_empty.mp no, sdiff_empty] at bd
    exact xp.ne' bd
  have op : IsOpen (interior X \ T) := isOpen_interior.sdiff tc
  have a := congrArg (fun μ : Measure ((Fin d → ℝ) × ℝ) => μ (interior X \ T)) same
  simp only [Measure.restrict_apply op.measurableSet] at a
  have iX : (interior X \ T) ∩ X = interior X \ T :=
    inter_eq_left.mpr (fun _ h => interior_subset h.1)
  have iT : (interior X \ T) ∩ T = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
    exact fun h => h.1.2 h.2
  rw [iX, iT, measure_empty] at a
  have contained := closure_minimal (Set.sdiff_eq_empty.mp ((op.measure_eq_zero_iff volume).mp
    a)) tc
  rwa [xv.closure_interior_eq_closure_of_nonempty_interior int, xc.isClosed.closure_eq] at
    contained

/-- Equality in unit-volume midpoint Brunn-Minkowski forces actual compact
convex bodies to be translates as sets, by the single difference of centroids.
No homothety, translation or projected-law premise is supplied. -/
theorem actual_unit_midpoint_forces_translation {d : ℕ} (X Y M : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (mc : IsCompact M) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mn : M.Nonempty) (xv : Convex ℝ X) (yv : Convex ℝ Y) (mv : Convex ℝ M)
    (ox : volume.real X = 1) (oy : volume.real Y = 1) (om : volume.real M = 1)
    (inc : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ⊆ M) :
    X = (fun x => x + (unitRoofCentroid X-unitRoofCentroid Y)) '' Y := by
  let := roofHaar d
  let v := unitRoofCentroid X-unitRoofCentroid Y
  let μ : Measure ((Fin d → ℝ) × ℝ) := volume.restrict X
  let ν : Measure ((Fin d → ℝ) × ℝ) := volume.restrict Y
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr xc.measure_ne_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr yc.measure_ne_top
  let f := fun x : (Fin d → ℝ) × ℝ => x + v
  have fm : Measurable f := measurable_add_const v
  have em : MeasurableEmbedding f := (MeasurableEquiv.addRight v).measurableEmbedding
  have shift : MeasurePreserving f ν (volume.restrict (f '' Y)) :=
    (measurePreserving_add_right volume v).restrict_image_emb em Y
  have law : μ = ν.map f := by
    apply Measure.ext_of_charFunDual
    funext u
    by_cases zero : u=0
    · subst u
      have masses : μ.real univ=(ν.map f).real univ := by
        rw [map_measureReal_apply fm MeasurableSet.univ, preimage_univ]
        exact ((measureReal_restrict_apply_univ (μ := volume) X).trans ox).trans
          ((measureReal_restrict_apply_univ (μ := volume) Y).trans oy).symm
      have sameMass : μ univ=(ν.map f) univ :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp masses
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
      change charFun (μ.map (fun _ => (0 : ℝ))) 1 = charFun ((ν.map f).map (fun _ => (0 : ℝ))) 1
      rw [Measure.map_const, Measure.map_const, sameMass]
    · have sur := onto_of_nonzero_probe zero
      obtain ⟨c, hc⟩ := actual_midpoint_projected_quantiles_translate X Y M xc yc mc xn yn mn xv
        yv mv ox oy om inc u sur
      obtain ⟨p, cval⟩ := projected_quantile_shift_is_centroid X Y xc yc xn yn xv yv ox oy u sur c
        hc
      rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, Measure.map_map
        u.continuous.measurable fm]
      have funEq : (u ∘ f) = fun x => u x + c := by
        funext x
        change u (x + v)=u x + c
        rw [map_add, cval]
      rw [funEq]
      exact congrArg (fun ρ : Measure ℝ => charFun ρ 1) p
  have same : volume.restrict X=volume.restrict (f '' Y) := law.trans shift.map_eq
  have tc : IsCompact (f '' Y) := yc.image (continuous_id.add_const v)
  have tv : Convex ℝ (f '' Y) := by
    have setEq : f '' Y = v +ᵥ Y := by
      change (fun x => x + v) '' Y = (fun x => v + x) '' Y
      simp only [add_comm _ v]
    rw [setEq]
    exact yv.vadd v
  have rx : 0 < volume.real X := ox.symm ▸ zero_lt_one
  have xp : 0 < volume X := (ENNReal.toReal_pos_iff.mp rx).1
  have tp : 0 < volume (f '' Y) := by
    have pos := (ENNReal.toReal_pos_iff.mp (show 0<volume.real Y by rw [oy];exact zero_lt_one)).1
    change 0 < volume ((fun x => x + v) '' Y)
    rw [image_add_right, measure_preimage_add_right]
    exact pos
  exact Subset.antisymm (subset_of_equal_restrictions xc tc.isClosed xv xp same)
    (subset_of_equal_restrictions tc xc.isClosed tv tp same.symm)

end C181Broader
