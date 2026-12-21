/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Compact

/-! # Uniform interior estimates for a compact smooth family and any Haar measure -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : P → VF E} {X : P → ι → VF E} {q : P → ι → Coeff E}
  {A : Set P} {O U : Set E}
open VectorForm (Word)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
open Subelliptic.Localizer (Weak)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem select_family (k : IsCompact A) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (g : P → E → F)
      (j : ContDiff ℝ ∞ g.uncurry) (l : ℝ → A) : Family (fun r => g (l r)) :=
    ⟨P,_,_,A,fun r => (l r).val,g.uncurry,k,fun r => (l r).property,j,fun _ _ => rfl⟩

theorem compact_estimate (ν : Measure E) [ν.IsAddHaarMeasure]
    (o : IsOpen O) (u : IsCompact U) (v : U ⊆ O)
    (k : IsCompact A)
    (t : ContDiff ℝ ∞ (fun z : P × E => (T z.1).val z.2))
    (x : ∀ i, ContDiff ℝ ∞ (fun z : P × E => (X z.1 i).val z.2))
    (a : ∀ i, ContDiff ℝ ∞ (fun z : P × E => (q z.1 i).val z.2))
    (b : ∀ p ∈ A, ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
      Subelliptic.Rank (T p) (X p) L) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ A, ∀ f : E → ℝ, IntegrableOn f O ν → ContinuousOn f O →
      (∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
        Weak L ν f (T s) (X s) (q s)) →
      ∀ y ∈ U, ‖iteratedFDeriv ℝ n f y‖ ≤ B * (∫ z in O, |f z| ∂ν) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E :=
    (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm
  let μ := Measure.map e (volume : Measure H)
  have := e.isAddHaarMeasure_map (volume : Measure H)
  obtain ⟨C,c,d⟩ := estimate e (q:=fun s : A => q s) o u v
    (fun L i => compact_rank k t x (K:=L) (fun s j => b s j L i))
    (select_family k (fun p => (T p).val) t)
    (fun l i => select_family k (fun p => (X p i).val) (x i) l)
    (fun l i => select_family k (fun p => (q p i).val) (a i) l) n
  obtain ⟨r,g⟩ : ∃ r : NNReal, μ = r • ν := ⟨_,Measure.isAddLeftInvariant_eq_smul μ ν⟩
  refine ⟨C*r,by positivity,fun s hs f i j l y hy => ?_⟩
  have i₁ : IntegrableOn f O μ := by
    rw [g,IntegrableOn,Measure.restrict_smul]
    exact i.smul_measure_nnreal
  have l₁ (L : TopologicalSpace.Compacts E) (w : (L : Set E) ⊆ O) :
      Weak L μ f (T s) (X s) (q s) := by
    intro φ
    rw [g,Measure.restrict_smul,integral_smul_nnreal_measure,l L w φ,smul_zero]
  have z := d ⟨s,hs⟩ f i₁ j l₁ y hy
  change _ ≤ C * ∫ z in O, |f z| ∂μ at z
  rw [g,Measure.restrict_smul,integral_smul_nnreal_measure] at z
  rw [mul_assoc]
  exact z

end
end LiYau.Varying
