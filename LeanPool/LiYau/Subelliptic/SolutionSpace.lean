/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Functional

/-! # The Banach space of L¹ solutions to the homogeneous equation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic.Localizer
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  {K : TopologicalSpace.Compacts E} {O : Set E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "H" => Lp ℝ 1 ν
variable [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}

variable (ν O T X q)

/-- The submodule of global square-integrable functions satisfying the local test equations. -/
def solutions : Submodule ℝ (H) :=
  ⨅ K : TopologicalSpace.Compacts E, ⨅ _ : (K : Set E) ⊆ O, ⨅ f : 𝓓_{K}(E, ℝ),
    ⨅ L : (H) →L[ℝ] ℝ, ⨅ _ : (∀ w, L w = ∫ y in K, w y * adj T X q f y ∂ν),
      LinearMap.ker L.toLinearMap

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem solutions_closed : IsClosed (solutions ν O T X q : Set (H)) := by
  simp only [solutions,Submodule.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun L => isClosed_iInter fun _ => L.isClosed_ker

variable {ν O T X q}
omit [FiniteDimensional ℝ E] in
theorem mem_solutions {w : H} :
    w ∈ solutions ν O T X q ↔
      ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Weak K ν w T X q := by
  simp only [solutions,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
  constructor
  · intro a K i f
    have d : Continuous (adj T X q f) :=
      (diff T f).contDiff.continuous.add (continuous_finsetSum _ fun j _ =>
        (diff _ (diff _ f)).contDiff.continuous.sub
          ((q j).property.continuous.mul (diff _ f).contDiff.continuous))
    obtain ⟨L,h⟩ := test_functional (ν:=ν) d K
    rw [← h]
    exact a K i f L h
  · intro a K i f L h
    rw [h]
    exact a K i f

variable [ν.IsAddHaarMeasure]
theorem solution_rep (o : IsOpen O)
    (b : ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Rank T X K)
    (v : solutions ν O T X q) :
    ∃ g : E → ℝ, ⇑v.val =ᵐ[ν.restrict O] g ∧ ∀ x ∈ O, ContDiffAt ℝ ∞ g x :=
  regularity (T:=T) (X:=X) (q:=q) o fun K i =>
    ⟨(L1.integrable_coeFn v.val).integrableOn,mem_solutions.mp v.property K i,b K i⟩

end
end LiYau.Subelliptic.Localizer
