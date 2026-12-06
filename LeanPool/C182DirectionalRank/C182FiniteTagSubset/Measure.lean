/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import all LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
import LeanPool.C182DirectionalRank.U22V.FourierCoefficientDuality
import Mathlib.MeasureTheory.Measure.Prod

/-! Typed same-space mask transport needed for common-law tagged voids.
No alternative kernel and no hypothesis about the common configuration law. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace
namespace C182FiniteTag
open C182TriadOp
open U22V (sampleDet)
variable {d m k : ℕ}

private def includeTag {S T : Finset (Fin m)} (ST : S ⊆ T) (i : S) : T :=
  ⟨i.val, ST i.property⟩

/-- Literal inclusion of the selected tag, with the same physical point. -/
def subsetProbeIncl {S T : Finset (Fin m)} (ST : S ⊆ T) :
    ProbePoint d S → ProbePoint d T :=
  Prod.map (fun i => ⟨i.val, ST i.property⟩) id

/-- On the single full spatial detector, retain exactly the selected labels. -/
def subsetProbeMask (S T : Finset (Fin m)) : Set (ProbePoint d T) :=
  {p | p.1.val ∈ S}

theorem subsetProbeMask_measurable (S T : Finset (Fin m)) :
    MeasurableSet (subsetProbeMask (d:=d) S T) := by
  change MeasurableSet (Prod.fst ⁻¹' {i : T | i.val ∈ S})
  exact measurable_fst (Set.to_countable _).measurableSet

private theorem included_count_measure {S T : Finset (Fin m)} (ST : S ⊆ T) :
    (Measure.count : Measure S).map (includeTag ST) =
      (Measure.count : Measure T).restrict {j : T | j.val ∈ S} := by
  let j := includeTag ST
  have ij : Injective j := fun a b h => Subtype.ext (congrArg (fun x : T => x.val) h)
  have mj : Measurable j := measurable_of_countable _
  have ran : Set.range j = {q : T | q.val ∈ S} := by
    ext q
    constructor
    · rintro ⟨i, hi⟩
      change q.val ∈ S
      rw [← hi]
      exact i.property
    · intro h
      exact ⟨⟨q.val,h⟩,Subtype.ext rfl⟩
  change (Measure.count : Measure S).map j = (Measure.count : Measure T).restrict _
  rw [← ran]
  ext B hB
  rw [Measure.map_apply mj hB,Measure.restrict_apply hB,
    Measure.count_apply (hB.preimage mj),Measure.count_apply (hB.inter (Set.to_countable
        _).measurableSet)]
  rw [← ij.encard_image,Set.image_preimage_eq_inter_range]

/-- Transport the exact selected pocket measure to the actual label-restricted
full pocket measure. No changes of Fourier coordinates or pocket weights. -/
theorem subsetProbe_measurePreserving {S T : Finset (Fin m)} (ST : S ⊆ T)
    (Ω : Fin m → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i)) :
    MeasurePreserving (subsetProbeIncl (d:=d) ST) (probeMeasure S Ω)
      ((probeMeasure T Ω).restrict (subsetProbeMask S T)) := by
  let e := subsetProbeIncl (d:=d) ST
  let μ := (Measure.count : Measure S).prod (volume : Measure (Site d))
  let ν := (Measure.count : Measure T).prod (volume : Measure (Site d))
  let D := subsetProbeMask (d:=d) S T
  have mj : Measurable (includeTag ST) := measurable_of_countable _
  have me : Measurable e := mj.prodMap measurable_id
  have mt := taggedSet_measurable T Ω meas
  have mm : MeasurableSet D := subsetProbeMask_measurable S T
  have dprod : {j : T | j.val ∈ S} ×ˢ (Set.univ : Set (Site d)) = D := by
    ext p
    simp [D,subsetProbeMask]
  have mapProd : μ.map e = ν.restrict D := by
    change Measure.map (Prod.map (includeTag ST) id)
        ((Measure.count : Measure S).prod (volume : Measure (Site d))) = ν.restrict D
    rw [← Measure.map_prod_map Measure.count volume mj measurable_id,
      included_count_measure ST,Measure.map_id,Measure.restrict_prod_eq_prod_univ,dprod]
  have pre : e ⁻¹' taggedSet T Ω = taggedSet S Ω := rfl
  refine ⟨me,?_⟩
  change (μ.restrict (taggedSet S Ω)).map e = (ν.restrict (taggedSet T Ω)).restrict D
  calc
    _ = (μ.map e).restrict (taggedSet T Ω) := by
      ext B hB
      rw [Measure.map_apply me hB,Measure.restrict_apply (hB.preimage me),
        Measure.restrict_apply hB,Measure.map_apply me (hB.inter mt),Set.preimage_inter,pre]
    _ = _ := by
      rw [mapProd,Measure.restrict_restrict mt,Measure.restrict_restrict mm,
        Set.inter_comm (taggedSet T Ω) D]

/-- Every Fredholm coefficient of the mask in the *whole* tagged measure is
exactly the original physical coefficient on the standalone selected
detector; the occupied band and all selected Gram entries are unchanged. -/
theorem restricted_mode_coefficient {S T : Finset (Fin m)} (ST : S ⊆ T)
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    C182Fredholm.coefficient ((probeMeasure T Ω).restrict (subsetProbeMask S T))
      (fun x y : ProbePoint d T =>
        ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2) n =
      modeCoefficient u S Ω A R n := by
  let μ := probeMeasure S Ω
  let ν := (probeMeasure T Ω).restrict (subsetProbeMask S T)
  let a := spinMeasure (k:=k) A
  let K := taggedKernel (d:=d) u unit T R
  let c := fun x y : ProbePoint d T =>
    ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2
  let : IsFiniteMeasure (probeMeasure T Ω) := finite_probeMeasure_of_bounded T Ω bound
  let : IsFiniteMeasure ν := inferInstanceAs
    (IsFiniteMeasure ((probeMeasure T Ω).restrict (subsetProbeMask S T)))
  let : IsFiniteMeasure a := finite_spinMeasure (k:=k) hA
  let e := subsetProbeIncl (d:=d) ST
  have point : MeasurePreserving e μ ν := subsetProbe_measurePreserving ST Ω meas
  have mp := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => point)
  have hI := (U22V.integrated_sampleDet_duality ν a K.amp K.continuous.measurable K.norm_le n).1
  change Integrable (sampleDet (K.modeKernel a) (n:=n)) _ at hI
  have ag (x y : ProbePoint d T) : K.modeKernel a x y = c x y :=
    exact_mode_inner u unit T A R hR x y
  have agfun : K.modeKernel a = c := funext fun x => funext (ag x)
  rw [agfun] at hI
  have hi : AEStronglyMeasurable (fun p => (sampleDet c (n:=n) p).re)
      ((Measure.pi fun _ : Fin n => μ).map (fun p i => e (p i))) := by
    rw [mp.map_eq]
    exact hI.re.aestronglyMeasurable
  have he := integral_map mp.measurable.aemeasurable hi
  rw [mp.map_eq] at he
  change (∫ p, (sampleDet c (n:=n) p).re ∂Measure.pi (fun _ : Fin n => ν)) / n.factorial =
    (∫ p : Fin n → ProbePoint d S, (sampleDet c (fun i => e (p i))).re
      ∂Measure.pi (fun _ : Fin n => μ)) / n.factorial
  exact congrArg (fun t : ℝ => t / n.factorial) he

end C182FiniteTag
