/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Identity

/-! # Smooth localization of a caloric function on spacetime -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}

theorem local_test (o : IsOpen O) (c : Caloric Y (euclideanCorrection Y) w O)
    (j : (K : Set (D)) ⊆ O) :
    ∃ L : TopologicalSpace.Compacts (D), (K : Set (D)) ⊆ L ∧ ∃ g : 𝓓_{L}(ℝ × X, ℝ),
      EqOn g w.uncurry K ∧ ∀ z ∈ K,
        (∑ i, second Y i g z) = δ temporal g z := by
  obtain ⟨χ,a,k,i,_,b⟩ := bump 𝓘(ℝ,ℝ × X) K.isCompact o j
  let L : TopologicalSpace.Compacts (D) := ⟨(K : Set (D)) ∪ tsupport χ,K.isCompact.union k⟩
  have d : ContDiff ℝ ∞ (χ * w.uncurry) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ tsupport χ
    · have r : ContMDiffAt 𝓘(ℝ,ℝ × X) Q ∞ id z :=
        (contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt)
      exact a.contDiff.contDiffAt.mul (contMDiffAt_iff_contDiffAt.mp
        (((c _ (i h)).self_of_nhds.1).comp z r))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show χ y = 0 from hy]
  let g : 𝓓_{L}(ℝ × X, ℝ) := ⟨χ * w.uncurry,d,fun z hz => by
    have e : z ∉ tsupport χ := fun p => hz (.inr p)
    simp [image_eq_zero_of_notMem_tsupport e]⟩
  have h (z : D) (hz : z ∈ K) : (g : (D) → ℝ) =ᶠ[𝓝 z] w.uncurry := by
    filter_upwards [b z hz] with y hy
    change χ y * _ = _
    rw [show χ y = 1 from hy,one_mul]
  refine ⟨L,subset_union_left,g,fun z hz => (h z hz).self_of_nhds,?_⟩
  rintro ⟨t,x⟩ m
  have u : (fun r => g (r,x)) =ᶠ[𝓝 t] fun r => w r x :=
    ((continuous_id.prodMk continuous_const).tendsto t).eventually (h _ m)
  have v : Function.curry g t =ᶠ[𝓝 x] w t :=
    ((continuous_const.prodMk continuous_id).tendsto x).eventually (h _ m)
  rw [← laplace_test]
  change laplace _ _ (Function.curry g t) x = along time g (t,x)
  rw [← along_time g.contDiff,laplace_congr _ _ v]
  exact ((c _ (j m)).self_of_nhds.2).symm.trans u.deriv_eq.symm

end
end LiYau.VectorForm.Parabolic
