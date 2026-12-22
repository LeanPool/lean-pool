/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Trip

/-! # Reachable slices depending smoothly on parameter and starting point -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}


local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] {x : X} {U : Set X} {r a t : ℝ}
variable [FiniteDimensional ℝ P] {α : P} {u : X} {Q : Submodule ℝ X}
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T J
open VectorField
variable (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))

local notation "B" => (P × X) × X
variable {ψ : ((P × X) × X) → X} {s : ℝ}

/-- Local full-rank chart data with an invertible slice derivative and a radius below the
given bound. -/
def Patch (Y : P → ι → VectorForm.Field J X) (α : P) (x : X) (r : ℝ) (Q : Submodule ℝ X) :=
  ∃ (s : ℝ) (u : X) (ψ : B → X), s < r ∧ u ∈ Q ∧
    BracketRank (Y α) (ψ ((α,x),u)) ∧
    (mfderiv J J (fun w => ψ ((α,x),w)) u).IsInvertible ∧
    (∀ᶠ z in 𝓝 ((α,x),u), ContDiffAt ℝ ∞ ψ z) ∧
    ∀ᶠ z in 𝓝 ((α,x),u), z.2 ∈ Q → ∃ t < s, Travel (Y z.1.1) z.1.2 (ψ z) t

omit [FiniteDimensional ℝ P] in
theorem start (b : BracketRank (Y α) x) (p : 0 < r) : Patch Y α x r ⊥ := by
  let ψ := fun z : B => z.1.2 + z.2
  refine ⟨r/2,0,ψ,half_lt_self p,Submodule.zero_mem _,by simpa [ψ],?_,?_,?_⟩
  · rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun w : X => x + id w) 0).IsInvertible
    rw [((hasFDerivAt_id (𝕜:=ℝ) (0:X)).const_add x).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩
  · exact Eventually.of_forall fun _ =>
      ((contDiff_snd.comp contDiff_fst).add contDiff_snd).contDiffAt
  refine Eventually.of_forall fun z i => ⟨0,half_pos p,?_⟩
  rw [Submodule.mem_bot] at i
  simp only [ψ,i,add_zero]
  exact Travel.refl _ _

omit [FiniteDimensional ℝ P] in
theorem maximal (b : BracketRank (Y α) x) (p : 0 < r) :
    ∃ Q, Patch Y α x r Q ∧ ∀ R, Q < R → ¬Patch Y α x r R := by
  classical
  let D (n : ℕ) := ∃ Q : Submodule ℝ X, Patch Y α x r Q ∧ Module.finrank ℝ Q = n
  let N := Nat.findGreatest D (Module.finrank ℝ X)
  have m : D N := Nat.findGreatest_spec (Submodule.finrank_le (⊥ : Submodule ℝ X))
    ⟨_,start b p,rfl⟩
  obtain ⟨Q,h,e⟩ := m
  refine ⟨Q,h,fun R l j => ?_⟩
  have a : Module.finrank ℝ R ≤ N := Nat.le_findGreatest R.finrank_le
    (show D (Module.finrank ℝ R) from ⟨R,j,rfl⟩)
  rw [← e] at a
  exact (Submodule.finrank_lt_finrank_of_lt l).not_ge a
end
end LiYau.Varying
