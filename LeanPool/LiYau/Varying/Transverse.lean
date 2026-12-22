/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Patch

/-! # A transverse generator increases the reachable dimension in families -/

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

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] [Fintype ι] in
theorem fiber (g : ∀ᶠ z in 𝓝 ((α, x), u), ContDiffAt ℝ ∞ ψ z) :
    ∀ᶠ z in 𝓝 u, ContMDiffAt J J ∞ (fun w => ψ ((α,x),w)) z := by
  have a : ContDiff ℝ ∞ (fun w : X => ((α,x),w)) := contDiff_const.prodMk contDiff_id
  filter_upwards [(a.continuous.tendsto u).eventually g] with z h
  exact contMDiffAt_iff_contDiffAt.mpr (h.comp z a.contDiffAt)

include c in
theorem enlarge (p : s < r) (a : u ∈ Q) (b : BracketRank (Y α) (ψ ((α, x), u)))
    (d : ∀ᶠ z in 𝓝 ((α, x), u), ContDiffAt ℝ ∞ ψ z)
    (k : ∀ᶠ z in 𝓝 ((α, x), u), z.2 ∈ Q → ∃ t < s, Travel (Y z.1.1) z.1.2 (ψ z) t)
    (i : ι) (o : mpullback J J (fun w => ψ ((α, x), w)) (Y α i).val u ∉ Q) :
    ∃ R, Q < R ∧ Patch Y α x r R := by
  have h : (mfderiv J J (fun w => ψ ((α,x),w)) u).IsInvertible := by
    by_contra j
    apply o
    rw [mpullback_apply,ContinuousLinearMap.inverse_of_not_isInvertible j]
    exact Q.zero_mem
  obtain ⟨L,R,l,m,n,j⟩ := slice_split (E:=X) (P:=Q) o a
  obtain ⟨s₁,p₁,p₂⟩ := exists_between p
  obtain ⟨F,e,f,w,t⟩ := trip c i α (ψ ((α,x),u)) (sub_pos.mpr p₁)
  let H := fun z : B => (z.1,R z.2)
  let G := fun z : B => (L z.2,z.1.1,ψ (H z))
  have C : ContDiff ℝ ∞ H := contDiff_fst.prodMk (R.contDiff.comp contDiff_snd)
  have D : Tendsto H (𝓝 ((α,x),u)) (𝓝 ((α,x),u)) := by
    simpa [H,n] using C.continuous.tendsto ((α,x),u)
  have y : ∀ᶠ z in 𝓝 ((α,x),u), ContDiffAt ℝ ∞ G z := by
    filter_upwards [D.eventually d] with z q
    exact (L.contDiff.comp contDiff_snd).contDiffAt.prodMk
      ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk (q.comp z C.contDiffAt))
  have Z : Tendsto G (𝓝 ((α,x),u)) (𝓝 ((0:ℝ),α,ψ ((α,x),u))) := by
    simpa [G,H,n,m] using y.self_of_nhds.continuousAt.tendsto
  refine ⟨_,l,s₁,u,F ∘ G,p₂,?_,?_,?_,?_,?_⟩
  · change R u ∈ Q
    rwa [n]
  · simpa [G,H,n,m,e]
  · exact slice_derivative_extend (v:=Y α i) h (fiber d).self_of_nhds m n j f
      (fun z => e (α,z)) w
  · filter_upwards [y,Z.eventually t] with z j₁ g
    exact g.1.comp z j₁
  filter_upwards [D.eventually k,Z.eventually t] with z l₁ g
  intro o₁
  obtain ⟨t₁,j₁,a₁⟩ := l₁ o₁
  obtain ⟨t₂,j₂,a₂⟩ := g.2
  exact ⟨t₁+t₂,by linarith,a₁.join a₂⟩
end
end LiYau.Varying
