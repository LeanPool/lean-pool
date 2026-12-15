/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import LeanPool.C182DirectionalRank.C182Joint.Slater
public import LeanPool.C182DirectionalRank.C182Law.CountMeasure

/-! The ordered spatial sectors with their Fourier/Slater determinant densities, mixed on
one common space. Marginals over detectors are pushforwards, not independent spectral samples. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory C182Fredholm C182Law
open scoped ComplexConjugate
namespace C182Joint

variable {I X : Type*} [MeasurableSpace X]
theorem tuple_measurable (n : ℕ) : Measurable (@Sigma.mk ℕ (fun n => Fin n → X) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)
theorem config_measurable {Y : Type*} [MeasurableSpace Y] {g : Config X → Y}
    (h : ∀ n, Measurable (fun p : Fin n → X => g ⟨n,p⟩)) : Measurable g := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs

/-- Configuration measure obtained by summing finite sectors with partition normalization. -/
def configLaw (μ : Measure X) (f : I → X → ℂ) (q : I → ℝ) : Measure (Config X) :=
  Measure.sum fun s : Finset I => (ENNReal.ofReal (Z q)⁻¹) • (sector μ f s).map (Sigma.mk s.card)
/-- Orthogonality of the feature family with prescribed squared norms `q`. -/
def Ort (μ : Measure X) (f : I → X → ℂ) (q : I → ℝ) [DecidableEq I] : Prop :=
  ∀ i j, (∫ y, f i y * conj (f j y) ∂μ) = if i=j then (q i:ℂ) else 0
theorem sector_diag [DecidableEq I] (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (q : I → ℝ)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ)
    (ho : Ort μ f q) (s : Finset I) :
    sector μ f s Set.univ = ENNReal.ofReal (monoWt q s) := by
  classical
  rw [sector_mass μ f s hi]
  have eq : gramMatrix μ (fun j : s => f j.val) = Matrix.diagonal (fun j : s => (q j.val:ℂ)) := by
    ext i j
    change (∫ y, f i.val y * conj (f j.val y) ∂μ) = _
    rw [ho]; simp only [Matrix.diagonal_apply,Subtype.ext_iff]
  rw [eq,Matrix.det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re,Finset.prod_coe_sort];rfl

theorem config_card [DecidableEq I] (μ : Measure X) [SigmaFinite μ]
    (f : I → X → ℂ) (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) (ho : Ort μ f q) :
    (configLaw μ f q).map Sigma.fst = countLaw q := by
  have hf : Measurable (Sigma.fst : Config X → ℕ) := config_measurable fun _ => measurable_const
  rw [configLaw,Measure.map_sum hf.aemeasurable,countLaw]
  congr 1;funext s
  rw [Measure.map_smul _ hf.aemeasurable,Measure.map_map hf (tuple_measurable _)]
  change _ • (Measure.map (fun _ => s.card) (sector μ f s)) = _
  rw [Measure.map_const,sector_diag μ f q hi ho,smul_smul]
  congr 1
  have hz : 0 < Z q := partition_pos q hn hs
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
  congr 1; unfold modeMass;ring

theorem config_probability [DecidableEq I] (μ : Measure X) [SigmaFinite μ]
    (f : I → X → ℂ) (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) (ho : Ort μ f q) :
    IsProbabilityMeasure (configLaw μ f q) := by
  constructor
  have hf : Measurable (Sigma.fst : Config X → ℕ) := config_measurable fun _ => measurable_const
  have eq := congrArg (fun m : Measure ℕ => m Set.univ) (config_card μ f q hn hs hi ho)
  let _ := countLaw_prob q hn hs
  simpa [Measure.map_apply hf MeasurableSet.univ] using eq
end C182Joint
