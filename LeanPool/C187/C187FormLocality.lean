/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NodalTiling
public import LeanPool.C187.C187WeakPartials
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The local form identities needed by the C187 Pass B tiling argument. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace C187

variable {ι : Type*} [Fintype ι]

theorem HasWeakPartials.congr {f h : EuclideanSpace ℝ ι → ℝ} {D : ι → EuclideanSpace ℝ ι → ℝ}
    (hD : HasWeakPartials f D) (heq : h =ᵐ[volume] f) : HasWeakPartials h D := by
  intro i φ hφ hs
  have hmul : (fun x ↦ h x * (fderiv ℝ φ x) (EuclideanSpace.basisFun ι ℝ i))
      =ᵐ[volume] (fun x ↦ f x * (fderiv ℝ φ x) (EuclideanSpace.basisFun ι ℝ i)) := by
    filter_upwards [heq] with x hx
    rw [hx]
  exact (integral_congr_ae hmul).trans (hD i φ hφ hs)

theorem HasWeakPartials.ae_eq {f : EuclideanSpace ℝ ι → ℝ} {D G : ι → EuclideanSpace ℝ ι → ℝ}
    (hD : HasWeakPartials f D) (hG : HasWeakPartials f G)
    (hDL2 : ∀ i, MemLp (D i) 2 volume) (hGL2 : ∀ i, MemLp (G i) 2 volume) (i : ι) :
    D i =ᵐ[volume] G i := by
  refine ae_eq_of_integral_contDiff_smul_eq ((hDL2 i).locallyIntegrable (by norm_num))
    ((hGL2 i).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hs
  have h := (hD i φ hφ hs).symm.trans (hG i φ hφ hs)
  simpa only [smul_eq_mul, mul_comm (φ _), neg_inj] using h

/-- L² weak differentiability of a real configuration-space L² class. -/
def HasL2WeakPartials (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) : Prop :=
  ∃ D : ι → EuclideanSpace ℝ ι → ℝ,
    HasWeakPartials (u : EuclideanSpace ℝ ι → ℝ) D ∧ ∀ i, MemLp (D i) 2 volume

/-- On the form domain this gives representatives of the unique weak derivatives.
Outside that domain its value is immaterial. -/
noncomputable def formPartials (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ι → EuclideanSpace ℝ ι → ℝ := by
  classical
  exact if h : HasL2WeakPartials u then h.choose else 0

theorem formPartials_ae_eq {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    {f : EuclideanSpace ℝ ι → ℝ} {D : ι → EuclideanSpace ℝ ι → ℝ} (hf : ⇑u =ᵐ[volume] f)
    (hD : HasWeakPartials f D) (hDL2 : ∀ i, MemLp (D i) 2 volume) (i : ι) :
    formPartials u i =ᵐ[volume] D i := by
  classical
  have hDu := hD.congr hf
  have hu : HasL2WeakPartials u := ⟨D, hDu, hDL2⟩
  simp only [formPartials, dite_eq_left hu]
  exact hu.choose_spec.1.ae_eq hDu hu.choose_spec.2 hDL2 i

theorem formPartials_memLp {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hu : HasL2WeakPartials u) (i : ι) :
    MemLp (formPartials u i) 2 volume := by
  classical
  simp only [formPartials, dite_eq_left hu]
  exact hu.choose_spec.2 i

/-- Absolute quadratic integrability for a real multiplication weight. -/
def WeightFinite (W f : EuclideanSpace ℝ ι → ℝ) : Prop := Integrable (fun x ↦ |W x| * f x ^ 2)

theorem WeightFinite.congr {W f h : EuclideanSpace ℝ ι → ℝ} (hW : WeightFinite W f)
    (heq : h =ᵐ[volume] f) : WeightFinite W h := by
  refine Integrable.congr hW ?_
  filter_upwards [heq] with x hx
  rw [hx]

theorem WeightFinite.indicator {W f : EuclideanSpace ℝ ι → ℝ} (hW : WeightFinite W f)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) : WeightFinite W (s.indicator f) := by
  refine (Integrable.indicator hW hs).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

theorem WeightFinite.integrable_mul {W f h : EuclideanSpace ℝ ι → ℝ}
    (hf : WeightFinite W f) (hh : WeightFinite W h)
    (hW : AEMeasurable W volume) (hf₂ : MemLp f 2 volume) (hh₂ : MemLp h 2 volume) :
    Integrable (fun x ↦ W x * f x * h x) := by
  refine ((Integrable.add hf hh).const_mul (1 / 2)).mono'
    ((hW.aestronglyMeasurable.mul hf₂.aestronglyMeasurable).mul hh₂.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  calc
    |W x| * |f x| * |h x| = |W x| * (|f x| * |h x|) := mul_assoc _ _ _
    _ ≤ |W x| * ((|f x| ^ 2 + |h x| ^ 2) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith [sq_nonneg (|f x| - |h x|)]
    _ = 1 / 2 * (|W x| * f x ^ 2 + |W x| * h x ^ 2) := by
      rw [sq_abs, sq_abs]
      ring

/-- The Schrödinger form in oscillator units, evaluated on its real form domain. -/
noncomputable def weightedSchrodingerForm (U V : EuclideanSpace ℝ ι → ℝ) (g : ℝ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))) : ℝ :=
  (1 / 2) * (∑ i, ∫ x, formPartials u i x * formPartials v i x) +
    (∫ x, U x * u x * v x) + g * (∫ x, V x * u x * v x)

private theorem restricted_product {α : Type*} {s : Set α} (f : α → ℝ) (x : α) :
    s.indicator f x * s.indicator f x = f x * s.indicator f x := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

private theorem restricted_weighted_product {α : Type*} {s : Set α}
    (W f : α → ℝ) (x : α) :
    W x * s.indicator f x * s.indicator f x = W x * f x * s.indicator f x := by
  simp only [mul_assoc, restricted_product]

/-- With the indicator formula for weak partials, the restriction pairs
with itself exactly as it pairs with its parent in the Schrödinger form. -/
theorem weightedSchrodingerForm_indicator {U V f : EuclideanSpace ℝ ι → ℝ} {g : ℝ}
    {D : ι → EuclideanSpace ℝ ι → ℝ} {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s)
    (hf : MemLp f 2 volume) (hD : HasWeakPartials f D) (hDL2 : ∀ i, MemLp (D i) 2 volume)
    (hDcut : HasWeakPartials (s.indicator f) (fun i ↦ s.indicator (D i))) :
    let u := hf.toLp f
    let v := (hf.indicator hs.nullMeasurableSet).toLp (s.indicator f)
    weightedSchrodingerForm U V g v v = weightedSchrodingerForm U V g u v := by
  let hcut := hf.indicator hs.nullMeasurableSet
  let u := hf.toLp f
  let v := hcut.toLp (s.indicator f)
  change weightedSchrodingerForm U V g v v = weightedSchrodingerForm U V g u v
  have hkin : (∑ i, ∫ x, formPartials v i x * formPartials v i x) =
      ∑ i, ∫ x, formPartials u i x * formPartials v i x := by
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [formPartials_ae_eq hf.coeFn_toLp hD hDL2 i,
      formPartials_ae_eq hcut.coeFn_toLp hDcut (fun j ↦ (hDL2 j).indicator hs.nullMeasurableSet) i]
      with x hu hv
    rw [hu, hv, restricted_product]
  have hw (W : EuclideanSpace ℝ ι → ℝ) : (∫ x, W x * v x * v x) = ∫ x, W x * u x * v x := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hcut.coeFn_toLp] with x hu hv
    change u x = f x at hu
    change v x = s.indicator f x at hv
    rw [hu, hv, restricted_weighted_product]
  simp only [weightedSchrodingerForm, hkin, hw]

end C187

end
