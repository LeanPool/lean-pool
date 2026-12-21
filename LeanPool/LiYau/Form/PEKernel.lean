/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedCut
public import LeanPool.LiYau.PoissonLocal

/-! # The Poisson estimate kernel with the bounded generator algebra -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel
variable [CompleteSpace X] [Nonempty X] {R C : ℝ}

/-- The intrinsic heat kernel equipped with the data for the local Poisson estimate. -/
def intrinsicPE (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) (hr : 0 < R) (W : h.HasWBE d p R C) : PEKernel X := by
  let : ProperSpace X := h.intrinsic_proper d m
  have J := K.intrinsicHeat_kernel h d m
  refine {
    toCutKernel := K.boundedCut h d m B
    LDom := D.BoundedLaplacian
    Lb_LDom := ?_
    L_local := fun _ _ i _ o _ e => h.laplacian_local i.1 o e
    Γb_meas := h.localBilin_measurable d
    product := fun _ _ _ _ i j _ _ => K.boundedLaplacian_product d W hr j i
    ftc := fun _ _ i _ ht => J.laplacian_ftc i.1 ht
    semigroup_int := ?_ }
  · intro f M i
    change D.GeneratorBound f M ∧ (∃ N, ∀ x, |f x| ≤ N) at i
    obtain ⟨g,l,c,b⟩ := i.1.laplacian
    exact ⟨g,⟨l,i.2,M,i.1.1,b⟩,c,b⟩
  intro f g l _ t ht φ i k
  obtain ⟨a,u,e,j,q⟩ := l.1
  exact J.semigroup_int d e j q ht i k

end Kernel
end IsDirichlet
end
end LiYau.FormData
