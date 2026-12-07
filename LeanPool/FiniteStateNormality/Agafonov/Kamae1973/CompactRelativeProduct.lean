/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactConditionalCellLaws
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Relative Bernoulli products on quantization fibers

The conditional cell laws define a nonstationary product measure realizing
a prescribed quantized sequence. Its finite-coordinate marginals are the
corresponding products of conditional cell laws. Kamae (1973), Section 2.3,
pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory
open scoped BigOperators ENNReal

/-- The nonstationary product of the conditional laws on the prescribed
quantization cells. Kamae (1973), Section 2.3, pp. 123–124. -/
noncomputable def relativeBernoulliMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X)
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) : Measure (ℕ → X) :=
  Measure.infinitePi (fun i : ℕ => conditionalCellMeasure P q (y i))

/-- The expected value of a finite-window observable under the product of
the conditional laws specified by a finite label word. Kamae (1973),
Section 2.3, pp. 123–124. -/
noncomputable def relativeWindowExpectation
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X)
    (q : CompactQuantization X P)
    (r : ℕ) (F : (Fin r → X) → ℝ)
    (u : Fin r → Fin q.size) : ℝ :=
  ∫ w : Fin r → X, F w ∂
    (Measure.pi (fun j : Fin r => conditionalCellMeasure P q (u j)))

/-- The finite set of coordinates used by a window, represented as the
injective image of its finite index type. -/
private def relativeWindowIndexSet (i r : ℕ) : Finset ℕ :=
  (Finset.range r).map
    ⟨fun j => i + j, fun _ _ hab => Nat.add_left_cancel hab⟩

/-- The direct indexing equivalence between a finite window and its image
inside the natural-number coordinates. -/
private def relativeWindowIndexEquiv (i r : ℕ) :
    Fin r ≃ ↥(relativeWindowIndexSet i r) where
  toFun j :=
    ⟨i + j.val,
      Finset.mem_map.mpr
        ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩⟩
  invFun k :=
    ⟨k.val - i, by
      rcases Finset.mem_map.mp k.property with ⟨j, hj, hjk⟩
      have hj' : j < r := Finset.mem_range.mp hj
      have hjk' : i + j = k.val := hjk
      omega⟩
  left_inv j := by
    apply Fin.ext
    simp
  right_inv k := by
    apply Subtype.ext
    rcases Finset.mem_map.mp k.property with ⟨j, hj, hjk⟩
    have hjk' : i + j = k.val := hjk
    change i + (k.val - i) = k.val
    omega

/-- Every coordinate in the image has the expected offset from the start
of the window. -/
private theorem relativeWindowIndexEquiv_val
    (i r : ℕ) (k : ↥(relativeWindowIndexSet i r)) :
    i + ((relativeWindowIndexEquiv i r).symm k).val = k.val := by
  classical
  rcases Finset.mem_map.mp k.property with ⟨j, hj, hjk⟩
  have hj' : j < r := Finset.mem_range.mp hj
  let j' : Fin r := ⟨j, hj'⟩
  have heq : relativeWindowIndexEquiv i r j' = k := by
    apply Subtype.ext
    exact hjk
  have hsymm : (relativeWindowIndexEquiv i r).symm k = j' := by
    apply (relativeWindowIndexEquiv i r).injective
    calc
      relativeWindowIndexEquiv i r
          ((relativeWindowIndexEquiv i r).symm k) = k :=
        (relativeWindowIndexEquiv i r).apply_symm_apply k
      _ = relativeWindowIndexEquiv i r j' := heq.symm
  have hval :
      ((relativeWindowIndexEquiv i r).symm k).val = j :=
    congrArg Fin.val hsymm
  calc
    i + ((relativeWindowIndexEquiv i r).symm k).val = i + j := by
      rw [hval]
    _ = k.val := hjk

/-- The relative Bernoulli product is a probability measure. Kamae (1973),
Section 2.3, pp. 123–124. -/
theorem relativeBernoulli_probability
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) :
    IsProbabilityMeasure (relativeBernoulliMeasure P q y) := by
  let : ∀ i : ℕ,
      IsProbabilityMeasure (conditionalCellMeasure P q (y i)) :=
    fun i => conditionalCellMeasure_probability P q (y i)
  change IsProbabilityMeasure
    (Measure.infinitePi
      (fun i : ℕ => conditionalCellMeasure P q (y i)))
  infer_instance

/-- Almost every sequence under the relative Bernoulli product has exactly
the prescribed quantization code. Kamae (1973), Section 2.3,
pp. 123–124. -/
theorem relativeBernoulli_exact_code_ae
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) :
    ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
      quantizeSequence q ω = y := by
  classical
  let μ : ℕ → Measure X :=
    fun i => conditionalCellMeasure P q (y i)
  let : ∀ i : ℕ, IsProbabilityMeasure (μ i) :=
    fun i => conditionalCellMeasure_probability P q (y i)
  have hcoordinate (i : ℕ) :
      ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
        q.code (ω i) = y i := by
    have hcell : ∀ᵐ x ∂μ i, q.code x = y i := by
      rw [ae_iff]
      simpa [quantizationCell, Set.compl_def] using
        (conditionalCellMeasure_support P q (y i))
    have hCodeMeas :
        MeasurableSet {x : X | q.code x = y i} := by
      convert q.measurable_code (measurableSet_singleton (y i)) using 1
      ext x
      simp
    have hcell' :
        ∀ᵐ x ∂(Measure.infinitePi μ).map
          (fun ω : ℕ → X => ω i), q.code x = y i := by
      rw [Measure.infinitePi_map_eval μ i]
      exact hcell
    have hEval :
        ∀ᵐ ω ∂Measure.infinitePi μ, q.code (ω i) = y i :=
      (ae_map_iff (measurable_pi_apply i).aemeasurable hCodeMeas).1 hcell'
    simpa [relativeBernoulliMeasure, μ] using hEval
  have hcoordinates :
      ∀ᵐ ω ∂(relativeBernoulliMeasure P q y),
        ∀ i : ℕ, q.code (ω i) = y i :=
    ae_all_iff.2 hcoordinate
  filter_upwards [hcoordinates] with ω hω
  funext i
  exact hω i

/-- The finite-window marginal of the relative Bernoulli product is the
product of the corresponding conditional cell laws. Kamae (1973),
Section 2.3, pp. 123–124. -/
theorem relativeWindow_integral
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (∫ ω : ℕ → X, F (compactWindow ω i r) ∂
      (relativeBernoulliMeasure P q y)) =
      relativeWindowExpectation P q r F
        (fun j : Fin r => y (i + j.val)) := by
  classical
  let s : Finset ℕ := relativeWindowIndexSet i r
  let e : Fin r ≃ ↥s := relativeWindowIndexEquiv i r
  let μ : ℕ → Measure X :=
    fun k => conditionalCellMeasure P q (y k)
  let ν : Fin r → Measure X :=
    fun j => conditionalCellMeasure P q (y (i + j.val))
  let : ∀ k : ℕ, IsProbabilityMeasure (μ k) :=
    fun k => conditionalCellMeasure_probability P q (y k)
  let : ∀ j : Fin r, IsProbabilityMeasure (ν j) :=
    fun j => conditionalCellMeasure_probability P q (y (i + j.val))
  have hindex (k : ↥s) :
      i + (e.symm k).val = k.val :=
    relativeWindowIndexEquiv_val i r k
  have hcoordinateMeasures :
      (fun k : ↥s => μ k.val) =
        (fun k : ↥s => ν (e.symm k)) := by
    funext k
    dsimp [μ, ν]
    rw [hindex k]
  have hPres0 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm)
        (Measure.pi (fun k : ↥s => ν (e.symm k)))
        (Measure.pi ν) :=
    measurePreserving_piCongrLeft (μ := ν) e.symm
  have hPres :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm)
        (Measure.pi (fun k : ↥s => μ k.val))
        (Measure.pi ν) := by
    simpa only [hcoordinateMeasures] using hPres0
  have hg :
      AEStronglyMeasurable
        (fun v : ↥s → X =>
          F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm v))
        (Measure.pi (fun k : ↥s => μ k.val)) := by
    exact
      ((hF.measurable.comp
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm).measurable)
        ).aestronglyMeasurable
  have hRestr :
      (∫ ω : ℕ → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm
          (s.restrict ω)) ∂(relativeBernoulliMeasure P q y)) =
      (∫ v : ↥s → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm v) ∂
          (Measure.pi (fun k : ↥s => μ k.val))) := by
    change
      (∫ ω : ℕ → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm
          (s.restrict ω)) ∂(Measure.infinitePi μ)) = _
    exact integral_restrict_infinitePi (μ := μ) hg
  have hcoord (j : Fin r) : (e j).val = i + j.val := rfl
  have hwindow (ω : ℕ → X) :
      compactWindow ω i r =
        MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm
          (s.restrict ω) := by
    funext j
    calc
      compactWindow ω i r j = ω (i + j.val) := rfl
      _ = ω ((e j).val) := by rw [hcoord j]
      _ = (s.restrict ω) (e j) := rfl
      _ = (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm
            (s.restrict ω)) j := by
        symm
        simpa using
          (MeasurableEquiv.piCongrLeft_apply_apply
            e.symm (β := fun _ : Fin r => X) (s.restrict ω) (e j))
  have hIntPi :
      (∫ v : ↥s → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm v) ∂
          (Measure.pi (fun k : ↥s => μ k.val))) =
      (∫ w : Fin r → X, F w ∂(Measure.pi ν)) := by
    exact hPres.integral_comp
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm).measurableEmbedding
      F
  calc
    (∫ ω : ℕ → X, F (compactWindow ω i r) ∂
      (relativeBernoulliMeasure P q y)) =
      (∫ ω : ℕ → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm
          (s.restrict ω)) ∂(relativeBernoulliMeasure P q y)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (fun ω => congrArg F (hwindow ω))
    _ = (∫ v : ↥s → X,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e.symm v) ∂
          (Measure.pi (fun k : ↥s => μ k.val))) := hRestr
    _ = (∫ w : Fin r → X, F w ∂(Measure.pi ν)) := hIntPi
    _ = relativeWindowExpectation P q r F
        (fun j : Fin r => y (i + j.val)) := by
      simp [relativeWindowExpectation, ν]

end Agafonov.Kamae1973
