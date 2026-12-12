/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.ConstituentPhysical

/-! The physical (Eulerian) coefficient assembled from the chart pieces of a family. In the
native chart of the piece `p`, with the actual context `actual p` selected, the dimensional sample
is `B_{p,γ,d,I}(t,y) = 𝔞_{p,c,γ,d,I}(t, y, y/e) = ν e^{d-2} a♭(t, y/E, y/e)`. The Eulerian array
of the piece is its exact inverse Piola/chain-rule transport (`transportedCoeff`)
along `Υ = Φ_p(t,·)⁻¹` (chart coordinate `y = Υ(x)`); the physical array is the sum over the
pieces with the prescribed time partition `weight`. A pure order `d` of a piece contributes to the
orders `2,…,d` of the physical array. The sum over constituents is taken here only to give the
PDE coefficient `A(t,x)`; the sampled envelope treats constituents separately. Fiber lists are
not the physical coefficient: a single physical coefficient or its diagonal jets do not
determine the independent fields. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev

namespace AVRegularity

variable {ι : Type*} {h : ι → Type*} [∀ i, NormedAddCommGroup (h i)] [∀ i, NormedSpace ℝ (h i)]
  {D : ℕ} {P : Type*} {Ctx : P → Type*}

/-- The physical coefficient `a^phys_{vu,d}(t,x)` of the order-`d` part of the edge `u → v`: the
sum over its constituents `γ` of `constituentPhysical`. -/
def physicalCoefficient (F : ChartedFamily ι h D P Ctx) (ν e E : ℝ) (actual : ∀ p, Ctx p)
    (v u : ι) (d : ℕ) (t : ℝ) (x : Vec 2) :
    (PiLp 2 (fun _ : DerivativeWord2 (d - 1) => h u)) →L[ℝ] (PiLp 2 (fun _ : Fin 2 => h v)) :=
  ∑ γ : F.Γ v u, constituentPhysical F ν e E actual v u γ d t x

end AVRegularity
