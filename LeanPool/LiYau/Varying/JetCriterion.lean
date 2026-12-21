/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Taylor

/-! # Interior theorem from vanishing radius derivatives at the origin -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable {ψ : F × ℝ → E → F} {R : F × ℝ → ι → E → F}
  (c : ContDiff ℝ ∞ ψ.uncurry)
  (d : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × E => R z.1 i z.2))

variable [Fintype ι] {A : ι → F → ℝ}
include c in
theorem finite_jets {β : Type*} [Finite β] (w : β → Word ι)
    (l : ∀ i, (w i).length ≤ n)
    (r : Submodule.span ℝ (range (fun i => coordinateWord V (w i) x)) = ⊤)
    (b : BracketRank U 0) (m : ∀ p, ψ p 0 = p.1)
    (f : ∀ i, ContDiff ℝ ∞ (A i))
    (h : ∀ i q, ∀ k < n, iteratedDeriv k (errorTerm U V ψ i q) 0 = 0) :
    InteriorAt V A x := by
  let _ := Fintype.ofFinite β
  obtain ⟨R,d,j⟩ := remainder_of_jets c h
  exact approximate c d j w l r b m f

theorem dg_of_jets
    (h : ∀ V : ι → VectorForm.Field 𝓘(ℝ,F) F, BoundedSystem V → UniformRank V →
      ∀ n : ℕ, ∃ (s : ℕ) (U : ι → VectorForm.Field 𝓘(ℝ,Fin s → ℝ) (Fin s → ℝ))
        (ψ : (P) → (Fin s → ℝ) → F), BracketRank U 0 ∧
        (∀ p, ψ p 0 = p.1) ∧ ContDiff ℝ ∞ ψ.uncurry ∧
        ∀ i q, ∀ k < n, iteratedDeriv k (errorTerm U V ψ i q) 0 = 0) :
    DG08 F ι := by
  apply dg_of_approximation
  intro V b r n
  obtain ⟨s,U,ψ,a,m,g,j⟩ := h V b r n
  obtain ⟨R,d,e⟩ := remainder_of_jets g j
  exact ⟨s,U,ψ,R,a,m,g,d,e⟩
end
end LiYau.Varying
