/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173SharedCalibration
public import Mathlib.MeasureTheory.Integral.Pi

/-! Exact coordinate relabeling of the C173 physical operators and Gibbs law. -/

@[expose] public section

noncomputable section
open MeasureTheory MvPolynomial C173CollectiveCommutator C173OperatorWords
open scoped BigOperators ENNReal

namespace C173.Relabel

open C173.ScalarExtractor (force coupling)
open C173.SharedCalibration (gibbsWordExpectation)

variable {ι κ : Type*}

/-- New coordinate `i` is old coordinate `e i`. -/
def coordinates (e : κ ≃ ι) : (ι → ℝ) ≃ᵐ (κ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).symm

/-- Direct coordinate readback of the measurable equivalence. -/
theorem coordinates_apply (e : κ ≃ ι) (x : ι → ℝ) : coordinates e x = x ∘ e := by
  funext i
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

variable [Fintype ι] [Fintype κ]

/-- The coordinate bijection preserves the literal product Lebesgue measures. -/
theorem coordinates_preserves_volume (e : κ ≃ ι) :
    MeasurePreserving (coordinates e) volume volume :=
  MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e)
    (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e)

/-- The simultaneous relabeling preserves all three terms of the printed potential. -/
theorem quarticPotential_relabel (e : κ ≃ ι) (g h : ι → ℝ)
    (K : ι → ι → ℝ) (x : ι → ℝ) :
    quarticPotential (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) (x ∘ e) =
      quarticPotential g h K x := by
  have hK : (∑ i : κ, ∑ j : κ, K (e i) (e j) * x (e i) * x (e j)) =
      ∑ i : ι, ∑ j : ι, K i j * x i * x j := by
    calc
      _ = ∑ i : κ, ∑ j : ι, K (e i) j * x (e i) * x j := by
        apply Finset.sum_congr rfl
        intro i _
        exact e.sum_comp fun j ↦ K (e i) j * x (e i) * x j
      _ = _ := e.sum_comp fun i ↦ ∑ j : ι, K i j * x i * x j
  simp only [quarticPotential, Function.comp_apply, hK]
  rw [e.sum_comp (fun i ↦ g i * x i ^ 4), e.sum_comp (fun i ↦ h i * x i)]

private theorem gibbsWeight_relabel (e : κ ≃ ι) (g h : ι → ℝ) (K : ι → ι → ℝ)
    (T : ℝ) (x : ι → ℝ) :
    gibbsWeight (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T (coordinates e x) =
      gibbsWeight g h K T x := by
  simp only [coordinates_apply, gibbsWeight, quarticPotential_relabel]

private theorem gibbsNormalizer_relabel (e : κ ≃ ι) (g h : ι → ℝ)
    (K : ι → ι → ℝ) (T : ℝ) :
    gibbsNormalizer (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T =
      gibbsNormalizer g h K T := by
  unfold gibbsNormalizer
  rw [← (coordinates_preserves_volume e).integral_comp'
    (gibbsWeight (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T)]
  simp only [gibbsWeight_relabel]

/-- The old Gibbs measure transports to the literal normalized Gibbs measure with
all three parameter arrays relabeled. -/
theorem gibbsMeasure_preserving (e : κ ≃ ι) (g h : ι → ℝ)
    (K : ι → ι → ℝ) (T : ℝ) :
    MeasurePreserving (coordinates e) (gibbsMeasure g h K T)
      (gibbsMeasure (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T) := by
  let D (x : ι → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (gibbsWeight g h K T x / gibbsNormalizer g h K T)
  let D' (x : κ → ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (gibbsWeight (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T x /
      gibbsNormalizer (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T)
  have hd (x : ι → ℝ) : D' (coordinates e x) = D x := by
    simp only [D, D', gibbsWeight_relabel, gibbsNormalizer_relabel]
  refine ⟨(coordinates e).measurable, Measure.ext fun s hs ↦ ?_⟩
  change Measure.map (coordinates e) (volume.withDensity D) s = (volume.withDensity D') s
  have hp : MeasurableSet ((coordinates e) ⁻¹' s) := (coordinates e).measurable hs
  rw [Measure.map_apply (coordinates e).measurable hs, withDensity_apply _ hp,
    withDensity_apply _ hs, ← lintegral_indicator hp D, ← lintegral_indicator hs D']
  have hind : ((coordinates e) ⁻¹' s).indicator D =
      fun x ↦ s.indicator D' (coordinates e x) := by
    funext x
    by_cases hx : coordinates e x ∈ s
    · have hpx : x ∈ (coordinates e) ⁻¹' s := hx
      rw [Set.indicator_of_mem hpx, Set.indicator_of_mem hx, hd]
    · have hpx : x ∉ (coordinates e) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hpx, Set.indicator_of_notMem hx]
  rw [hind]
  exact (MeasurePreserving.lintegral_map_equiv (s.indicator D') (coordinates e)
    (coordinates_preserves_volume e)).symm

/-- Renaming a force polynomial agrees with relabeling its coordinate and its
linear, cubic, and field coefficients. -/
theorem rename_force_relabel (e : κ ≃ ι) (g h : ι → ℝ) (K : ι → ι → ℝ) (i : κ) :
    rename e (force (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e) i) = force K g h (e i) := by
  simp only [force, coupling, Function.comp_apply, map_add, map_mul, map_pow, map_sum, rename_C,
    rename_X]
  rw [e.sum_comp (fun j ↦ C (K (e i) j) * X j)]

private theorem rename_laplacian (e : κ ≃ ι) (p : Poly κ) :
    rename e (laplacian p) = laplacian (rename e p) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, map_sum,
    ← pderiv_rename e.injective]
  exact e.sum_comp (fun i ↦ pderiv i (pderiv i (rename e p)))

/-- The literal physical negative generator commutes with the same coordinate relabeling. -/
theorem rename_physicalOp_relabel (e : κ ≃ ι) (g h : ι → ℝ) (K : ι → ι → ℝ)
    (T : ℝ) (p : Poly κ) :
    rename e (physicalOp T (force (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e)) p) =
      physicalOp T (force K g h) (rename e p) := by
  simp only [physicalOp, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    rename_laplacian]
  congr 1
  simp only [firstOrder, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, map_sum]
  change (∑ i : κ, rename e
    (force (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e) i * pderiv i p)) =
      ∑ i : ι, force K g h i * pderiv i (rename e p)
  simp only [map_mul, rename_force_relabel, ← pderiv_rename e.injective]
  exact e.sum_comp (fun i ↦ force K g h i * pderiv i (rename e p))

private theorem rename_readout (e : κ ≃ ι) :
    rename e (readout : Poly κ) = (readout : Poly ι) := by
  simp only [readout, map_sum, rename_X]
  exact e.sum_comp X

/-- The unweighted readout multiplier commutes with the coordinate relabeling. -/
theorem rename_readoutOp (e : κ ≃ ι) (p : Poly κ) :
    rename e (mulOp readout p) = mulOp readout (rename e p) := by
  change rename e ((readout : Poly κ) * p) = (readout : Poly ι) * rename e p
  rw [map_mul, rename_readout]

/-- Evaluating a shared noncommutative word on the physical model commutes with
coordinate relabeling of all input coefficients and the polynomial vector. -/
theorem rename_evalObservablePolynomial (e : κ ≃ ι) (g h : ι → ℝ) (K : ι → ι → ℝ)
    (T : ℝ) (w : ObservablePolynomial) (p : Poly κ) :
    rename e (evalObservablePolynomial
      (physicalOp T (force (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e))) (mulOp readout) w p) =
      evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) w (rename e p) := by
  let Hnew := physicalOp T (force (fun j k ↦ K (e j) (e k)) (g ∘ e) (h ∘ e))
  let Hold := physicalOp T (force K g h)
  let Mnew := mulOp (readout : Poly κ)
  let Mold := mulOp (readout : Poly ι)
  have hletter (bs : List Bool) (p : Poly κ) :
      rename e (evalLetterWord Hnew Mnew bs p) = evalLetterWord Hold Mold bs (rename e p) := by
    induction bs generalizing p with
    | nil => rfl
    | cons b bs ih =>
      cases b
      · change rename e (evalLetterWord Hnew Mnew bs (Hnew p)) =
          evalLetterWord Hold Mold bs (Hold (rename e p))
        rw [ih, rename_physicalOp_relabel]
      · change rename e (evalLetterWord Hnew Mnew bs (Mnew p)) =
          evalLetterWord Hold Mold bs (Mold (rename e p))
        rw [ih, rename_readoutOp]
  change rename e (evalObservablePolynomial Hnew Mnew w p) =
    evalObservablePolynomial Hold Mold w (rename e p)
  refine MonoidAlgebra.induction_on (motive := fun v ↦
    rename e (evalObservablePolynomial Hnew Mnew v p) =
      evalObservablePolynomial Hold Mold v (rename e p)) w ?_ ?_ ?_
  · intro v
    have hv : FreeMonoid.ofList v.toList.reverse.reverse = v := by simp
    rw [← hv, evalObservablePolynomial_word, evalObservablePolynomial_word]
    exact hletter v.toList.reverse p
  · intro a b ha hb
    simp only [map_add, LinearMap.add_apply, ha, hb]
  · intro a b hb
    simp only [map_smul, LinearMap.smul_apply, hb]

/-- The exact Gibbs word expectation is invariant when the second model is
reindexed by any coordinate permutation, including the strength alignment. -/
theorem gibbsWordExpectation_relabel {n m : ℕ} (e : Fin m ≃ Fin n)
    (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (T : ℝ) (w : ObservablePolynomial) :
    gibbsWordExpectation (g ∘ e) (h ∘ e) (fun i j ↦ K (e i) (e j)) T w =
      gibbsWordExpectation g h K T w := by
  unfold gibbsWordExpectation
  rw [← (gibbsMeasure_preserving e g h K T).integral_comp']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [coordinates_apply, ← eval_rename, rename_evalObservablePolynomial, map_one]

end C173.Relabel
