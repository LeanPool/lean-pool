/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Product conditional determinant -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set

private theorem integrable_of_measurable_bounded {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x =>
      (Real.norm_eq_abs (f x)).trans_le (hC x))⟩

private theorem condExp_pi_prod {A : Type*} [MeasurableSpace A] {n : ℕ}
    (Q : Fin n → ProbabilityMeasure A) (m₀ : Fin n → MeasurableSpace A)
    (hm : ∀ i, m₀ i ≤ (inferInstance : MeasurableSpace A))
    (f g : Fin n → A → ℝ)
    (hf : ∀ i, Integrable (f i) (Q i).toMeasure)
    (hg : ∀ i, Integrable (g i) (Q i).toMeasure)
    (hgm : ∀ i, @Measurable _ _ (m₀ i) inferInstance (g i))
    (hce : ∀ i, condExp (m₀ i) (Q i).toMeasure (f i) =ᵐ[(Q i).toMeasure] g i) :
    let ν := Measure.pi (fun i => (Q i).toMeasure)
    let mπ := ⨆ i, (m₀ i).comap (fun X : Fin n → A => X i)
    condExp mπ ν (fun X => ∏ i, f i (X i)) =ᵐ[ν] fun X => ∏ i, g i (X i) := by
  classical
  dsimp only
  let ν := Measure.pi (fun i => (Q i).toMeasure)
  let mπ := ⨆ i, (m₀ i).comap (fun X : Fin n → A => X i)
  have hmπ : mπ ≤ MeasurableSpace.pi :=
    iSup_mono (fun i => MeasurableSpace.comap_mono (hm i))
  have hfπ : Integrable (fun X => ∏ i, f i (X i)) ν := Integrable.fintype_prod hf
  have hgπ : Integrable (fun X => ∏ i, g i (X i)) ν := Integrable.fintype_prod hg
  have hgmπ : @Measurable _ _ mπ inferInstance (fun X => ∏ i, g i (X i)) :=
    Finset.measurable_prod _ fun i _ => (hgm i).comp
      (@measurable_pi_apply (Fin n) (fun _ => A) m₀ i)
  -- Test on rectangles and factor their integrals coordinate by coordinate (eq:KMGmgsig).
  have hrect (S : Fin n → Set A) (hS : ∀ i, MeasurableSet[m₀ i] (S i)) :
      (∫ X in Set.pi univ S, ∏ i, g i (X i) ∂ν) =
        ∫ X in Set.pi univ S, ∏ i, f i (X i) ∂ν := by
    simp only [ν, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    calc
      _ = ∫ x in S i, condExp (m₀ i) (Q i).toMeasure (f i) x ∂(Q i).toMeasure :=
        integral_congr_ae (ae_restrict_of_ae (hce i).symm)
      _ = ∫ x in S i, f i x ∂(Q i).toMeasure :=
        setIntegral_condExp (hm i) (hf i) (hS i)
  have hwhole : (∫ X, ∏ i, g i (X i) ∂ν) = ∫ X, ∏ i, f i (X i) ∂ν := by
    simpa only [Set.pi_univ, setIntegral_univ] using hrect (fun _ => univ) (fun _ => .univ)
  -- Extend the rectangle identity to the product sigma algebra by the pi-lambda theorem.
  have hsets : ∀ S, MeasurableSet[mπ] S →
      (∫ X in S, ∏ i, g i (X i) ∂ν) = ∫ X in S, ∏ i, f i (X i) ∂ν := by
    apply @MeasurableSpace.induction_on_inter (Fin n → A) mπ
      (fun S _ => (∫ X in S, ∏ i, g i (X i) ∂ν) =
        ∫ X in S, ∏ i, f i (X i) ∂ν)
      (Set.pi univ '' Set.pi univ (fun i => {S : Set A | MeasurableSet[m₀ i] S}))
      (@generateFrom_pi (Fin n) (fun _ => A) _ m₀).symm
      (@isPiSystem_pi (Fin n) (fun _ => A) m₀)
    · simp only [Measure.restrict_empty, integral_zero_measure]
    · rintro _ ⟨S, hS, rfl⟩
      exact hrect S (fun i => hS i (mem_univ i))
    · intro S hS ih
      rw [setIntegral_compl (μ := ν) (f := fun X => ∏ i, g i (X i)) (hmπ S hS) hgπ,
        setIntegral_compl (μ := ν) (f := fun X => ∏ i, f i (X i)) (hmπ S hS) hfπ,
        hwhole, ih]
    · intro S hd hS ih
      rw [integral_iUnion (μ := ν) (f := fun X => ∏ i, g i (X i))
        (fun i => hmπ _ (hS i)) hd hgπ.integrableOn,
        integral_iUnion (μ := ν) (f := fun X => ∏ i, f i (X i))
          (fun i => hmπ _ (hS i)) hd hfπ.integrableOn]
      exact tsum_congr ih
  -- Conditional-expectation uniqueness now gives the product prediction.
  exact (ae_eq_condExp_of_forall_setIntegral_eq (μ := ν)
    (f := fun X => ∏ i, f i (X i)) (g := fun X => ∏ i, g i (X i)) hmπ hfπ
    (fun _ _ _ => hgπ.integrableOn) (fun S hS _ => hsets S hS)
    hgmπ.aestronglyMeasurable).symm

/-- The coordinate conditional laws give the conditional determinant under the product law,
as in eq:KMGmgsig and eq:KMGmg1. -/
theorem condExp_pi_det {A : Type*} [MeasurableSpace A] {n : ℕ}
    (Q : Fin n → ProbabilityMeasure A) (m₀ : Fin n → MeasurableSpace A)
    (hm : ∀ i, m₀ i ≤ (inferInstance : MeasurableSpace A))
    (f : Fin n → A → ℝ) (g : Fin n → Fin n → A → ℝ)
    (hf : ∀ j, Measurable (f j) ∧ ∃ C : ℝ, ∀ x, |f j x| ≤ C)
    (hg : ∀ i j, @Measurable _ _ (m₀ i) inferInstance (g i j) ∧
      ∃ C : ℝ, ∀ x, |g i j x| ≤ C)
    (hce : ∀ i j, condExp (m₀ i) (Q i).toMeasure (f j) =ᵐ[(Q i).toMeasure] g i j) :
    let ν := Measure.pi (fun i => (Q i).toMeasure)
    let mπ := ⨆ i, (m₀ i).comap (fun X : Fin n → A => X i)
    let F := fun X : Fin n → A => Matrix.det (fun i j => f j (X i))
    let G := fun X : Fin n → A => Matrix.det (fun i j => g i j (X i))
    Integrable F ν ∧ Integrable G ν ∧ condExp mπ ν F =ᵐ[ν] G := by
  classical
  dsimp only
  let ν := Measure.pi (fun i => (Q i).toMeasure)
  let mπ := ⨆ i, (m₀ i).comap (fun X : Fin n → A => X i)
  -- Bounded coordinate tests and predictions are integrable for each marginal.
  have hf_int (i j : Fin n) : Integrable (f j) (Q i).toMeasure :=
    integrable_of_measurable_bounded _ (hf j).1 (hf j).2
  have hg_int (i j : Fin n) : Integrable (g i j) (Q i).toMeasure :=
    integrable_of_measurable_bounded _ ((hg i j).1.mono (hm i) le_rfl) (hg i j).2
  let Fσ := fun (σ : Equiv.Perm (Fin n)) (X : Fin n → A) =>
    (Equiv.Perm.sign σ : ℝ) * ∏ i, f (σ i) (X i)
  let Gσ := fun (σ : Equiv.Perm (Fin n)) (X : Fin n → A) =>
    (Equiv.Perm.sign σ : ℝ) * ∏ i, g i (σ i) (X i)
  have hFσ (σ : Equiv.Perm (Fin n)) : Integrable (Fσ σ) ν :=
    (Integrable.fintype_prod (fun i => hf_int i (σ i))).const_mul _
  have hGσ (σ : Equiv.Perm (Fin n)) : Integrable (Gσ σ) ν :=
    (Integrable.fintype_prod (fun i => hg_int i (σ i))).const_mul _
  -- Each permutation term has the product conditional expectation from rectangles.
  have hceσ (σ : Equiv.Perm (Fin n)) : condExp mπ ν (Fσ σ) =ᵐ[ν] Gσ σ := by
    have hprod := condExp_pi_prod Q m₀ hm (fun i => f (σ i)) (fun i => g i (σ i))
      (fun i => hf_int i (σ i)) (fun i => hg_int i (σ i))
      (fun i => (hg i (σ i)).1) (fun i => hce i (σ i))
    exact (condExp_smul (Equiv.Perm.sign σ : ℝ)
      (fun X => ∏ i, f (σ i) (X i)) mπ).trans
      (hprod.mono fun X hX => congrArg (fun z => (Equiv.Perm.sign σ : ℝ) * z) hX)
  -- Expand by columns so each product uses exactly one factor from each coordinate.
  have hdet (M : Matrix (Fin n) (Fin n) ℝ) :
      M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hF : (fun X : Fin n → A => Matrix.det (fun i j => f j (X i))) =
      ∑ σ : Equiv.Perm (Fin n), Fσ σ := by
    funext X
    simpa only [Finset.sum_apply] using hdet (fun i j => f j (X i))
  have hG : (fun X : Fin n → A => Matrix.det (fun i j => g i j (X i))) =
      ∑ σ : Equiv.Perm (Fin n), Gσ σ := by
    funext X
    simpa only [Finset.sum_apply] using hdet (fun i j => g i j (X i))
  rw [hF, hG]
  refine ⟨integrable_finsetSum' _ (fun σ _ => hFσ σ),
    integrable_finsetSum' _ (fun σ _ => hGσ σ), ?_⟩
  -- Take the finite signed sum of the conditional permutation terms (eq:KMGmg1).
  refine (condExp_finsetSum (fun σ _ => hFσ σ) mπ).trans ?_
  filter_upwards [ae_all_iff.mpr hceσ] with X hX
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun σ _ => hX σ)

end PathLaws
