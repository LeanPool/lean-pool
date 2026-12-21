/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Endpoint

/-! # Uniform short-time reachability for compact families -/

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
theorem reach (b : BracketRank (Y α) x) (p : 0 < r) :
    ∀ᶠ z in 𝓝 (α,x), ∃ t < r, Travel (Y z.1) x z.2 t := by
  obtain ⟨s,u,ψ,j,_,_,f,g,k⟩ := full_patch c b (half_pos p)
  let y := ψ ((α,x),u)
  have a : ∀ᶠ z in 𝓝 ((α,x),y), ∃ t < s, Travel (Y z.1.1) z.1.2 z.2 t :=
    endpoint g.self_of_nhds f (show ∀ᶠ z in 𝓝 ((α,x),u),
        ∃ t < s, Travel (Y z.1.1) z.1.2 (ψ z) t from k.mono fun _ h => h Submodule.mem_top)
  have d : Continuous (fun z : P × X => ((z.1,x),y)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_const
  have e : Continuous (fun z : P × X => (z,y)) := continuous_id.prodMk continuous_const
  filter_upwards [(d.tendsto (α,x)).eventually a,(e.tendsto (α,x)).eventually a] with z h m
  obtain ⟨s₁,p₁,r₁⟩ := h
  obtain ⟨s₂,p₂,r₂⟩ := m
  exact ⟨s₁+s₂,by linarith,r₁.join r₂.reverse⟩

include c in
theorem chow (k : IsCompact A) (b : ∀ α ∈ A, BracketRank (Y α) x) (p : 0 < r) :
    ∃ U ∈ 𝓝 x, ∀ α ∈ A, ∀ y ∈ U, ∃ t < r, Travel (Y α) x y t := by
  let S := {z : P × X | ∃ t < r, Travel (Y z.1) x z.2 t}
  have j : A ×ˢ {x} ⊆ _root_.interior S := by
    rintro ⟨α,y⟩ ⟨a,h⟩
    change y = x at h
    subst y
    exact mem_interior_iff_mem_nhds.mpr (reach c (b α a) p)
  obtain ⟨W,U,_,o,g,h,i⟩ := generalized_tube_lemma k isCompact_singleton isOpen_interior j
  exact ⟨U,o.mem_nhds (h (mem_singleton x)),fun α a y l =>
    interior_subset (i (show (α,y) ∈ W ×ˢ U from ⟨g a,l⟩))⟩
end
end LiYau.Varying
