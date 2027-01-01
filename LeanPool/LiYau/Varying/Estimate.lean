/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Normalize

/-! # Uniform interior estimates for families of distributional solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)


variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

variable {S : Type*} [Fintype ι] {T : S → VF E} {X : S → ι → VF E}
  {q : S → ι → Coeff E} {w : S → E → ℝ} {φ χ ψ : E → ℝ} {δ : ℝ}
open VectorForm (Word)

open scoped Manifold
variable {O U : Set E}

theorem estimate (o : IsOpen O) (u : IsCompact U) (v : U ⊆ O)
    (b : ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O → CommonRank T X L)
    (t : ∀ a : ℝ → S, Family (fun r => (T (a r)).val))
    (x : ∀ a : ℝ → S, ∀ k, Family (fun r => (X (a r) k).val))
    (a : ∀ a : ℝ → S, ∀ k, Family (fun r => (q (a r) k).val))
    (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ∀ f : E → ℝ, IntegrableOn f O λ₀ → ContinuousOn f O →
      (∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
        Weak L λ₀ f (T s) (X s) (q s)) →
      ∀ y ∈ U, ‖iteratedFDeriv ℝ n f y‖ ≤ B * (∫ z in O, |f z| ∂λ₀) := by
  let m := fun f : E → ℝ => ∫ z in O, |f z| ∂λ₀
  let P (s : S) (f : E → ℝ) := IntegrableOn f O λ₀ ∧ ContinuousOn f O ∧
    ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O → Weak L λ₀ f (T s) (X s) (q s)
  let A := {z : S × (E → ℝ) // P z.1 z.2 ∧ m z.2 ≤ 1}
  let j : A → S := fun z => z.val.1
  have g : ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
      CommonRank (T ∘ j) (X ∘ j) L := by
    intro L e
    obtain ⟨D₀,C,c,k⟩ := b L e
    exact ⟨D₀,C,c,fun z => k (j z)⟩
  obtain ⟨C,c,k⟩ := normalized e (w:=fun z : A => z.val.2) (q:=q ∘ j) o u v g
    (fun l => t (j ∘ l)) (fun l => x (j ∘ l)) (fun l => a (j ∘ l))
    (fun z => z.property.1.1) (fun z => z.property.1.2.1)
    (fun z => z.property.2) (fun z => z.property.1.2.2) n
  refine ⟨C,c,fun s f i l h y hy => remove_normalization (P:=P s) y n m
    (fun v j g => k ⟨(s,v),j,g⟩ y hy) f (integral_nonneg fun _ => abs_nonneg _) ?_⟩
  intro r p
  refine ⟨⟨i.const_mul r,continuousOn_const.mul l,?_⟩,?_⟩
  · intro L z φ
    simp only [mul_assoc,integral_const_mul,h L z φ,mul_zero]
  simp only [m,abs_mul,abs_of_pos p,integral_const_mul]

end
end LiYau.Varying
