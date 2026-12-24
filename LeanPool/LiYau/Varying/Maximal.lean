/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Transverse

/-! # Full dimensionality of a maximal family of slices -/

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

include c in
theorem full_patch (b : BracketRank (Y α) x) (p : 0 < r) : Patch Y α x r ⊤ := by
  obtain ⟨Q,h,m⟩ := maximal b p
  suffices e : Q = ⊤ by rwa [← e]
  obtain ⟨s,u,ψ,j,a,l,f,g,k⟩ := h
  apply slice_top a (fiber g) f l
  intro i
  have t : Tendsto (fun w : X => ((α,x),w)) (𝓝 u) (𝓝 ((α,x),u)) :=
    (continuous_const.prodMk continuous_id).tendsto u
  have d := (g.self_of_nhds.continuousAt.tendsto.comp t).eventually
    (l.open_at (ψ:=Homeomorph.refl X) contMDiff_id contMDiff_id)
  filter_upwards [d,t.eventually (eventually_eventually_nhds.mpr g),
    t.eventually (eventually_eventually_nhds.mpr k)] with z r₁ g₁ k₁
  intro hz
  by_contra o
  obtain ⟨R,w,v⟩ := enlarge c j hz (ψ:=ψ) (α:=α) (x:=x) r₁ g₁ k₁ i o
  exact m R w v
end
end LiYau.Varying
