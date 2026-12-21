/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Transport

/-! # A local sufficient condition for scale independent interior estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] {G : Set P} {Y : P → ι → VectorForm.Field 𝓘(ℝ, E) E}
variable (k : IsCompact G) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × E => ((Y z.1 i).val z.2 : E)))
  (b : ∀ α ∈ G, BracketRank (Y α) x)
include k c b

variable {M : P → ι → E → ℝ} {y : F}

theorem criterion (m : U ∈ 𝓝 x) (q : 0 < r)
    (e : ∀ D ∈ 𝓝 x, ∃ C : ℝ, 1 ≤ C ∧ ∀ α ∈ G, Compare (Y α) (M α) x D C)
    (g : ∀ᶠ z in 𝓝 y, ∀ a : ℝ, 0 < a → a ≤ r →
      ∃ α ∈ G, ∃ φ : E → F, Zoom (Y α) W φ a U ∧ φ x = z ∧
        ∀ i w, w ∈ U → M α i w = a * B i (φ w)) :
    InteriorAt W B y := by
  obtain ⟨D,n,f,l⟩ := ball_image k c b W m
  obtain ⟨C,p,v⟩ := e D n
  refine ⟨r,C,q,p,?_⟩
  filter_upwards [g] with z h
  intro t a j d u
  obtain ⟨α,hα,φ,L₀,rfl,w⟩ := h a j d
  exact fun H N s hs => L₀.estimate j w (mem_of_mem_nhds n) f (l α hα φ a j L₀)
    (v α hα) H N hs

omit [FiniteDimensional ℝ P] in
theorem comparison [Nontrivial E] (D : Set E) (n : D ∈ 𝓝 x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ α ∈ G, Compare (Y α) (euclideanCorrection (Y α)) x D C := by
  obtain ⟨S₀,j,_,C,p,g⟩ := harnack k c b n (by norm_num : (0:ℝ) < 1/16)
    one_pos (by norm_num : (1:ℝ)/4 < 1)
  refine ⟨max C 1,le_max_right _ _,fun α hα w h l s hs => ?_⟩
  have i := mem_of_mem_nhds j
  exact (g α hα w h l s hs x i x i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (l (0,x) ⟨by norm_num,mem_of_mem_nhds n⟩))
end
end LiYau.Varying
