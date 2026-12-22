/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Orientation
public import LeanPool.LiYau.Form.Core

/-! # Closing the graph of the arclength derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)

/-- Two L² coordinates for a function and its atlas slope with respect to length measure. -/
abbrev Ambient (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :=
  PiLp 2 (fun _ : Option Unit => Lp ℝ 2 (μH[1] : Measure X))

/-- The graph of the atlas slope on compactly supported Lipschitz functions. -/
def core (T : Atlas X) : Submodule ℝ (Ambient X) where
  carrier := {a | ∃ f : X → ℝ, (∃ K, LipschitzWith K f) ∧ HasCompactSupport f ∧
    ⇑(a none) =ᵐ[ℓ] f ∧ ⇑(a (some ())) =ᵐ[ℓ] T.grad f}
  zero_mem' := by
    refine ⟨0,⟨0,LipschitzWith.const 0⟩,HasCompactSupport.zero,Lp.coeFn_zero _ _ _,?_⟩
    apply (Lp.coeFn_zero ℝ 2 ℓ).trans
    filter_upwards with x
    change 0 = T.grad (fun _ => 0) x
    exact (T.grad_bound (LipschitzWith.const 0) x |> abs_nonpos_iff.mp).symm
  add_mem' := by
    rintro a b ⟨u,⟨K,c⟩,k,e,h⟩ ⟨v,⟨L,d⟩,l,q,w⟩
    exact ⟨u+v,⟨_,c.add d⟩,k.add l,(Lp.coeFn_add _ _).trans (e.add q),
      (Lp.coeFn_add _ _).trans ((h.add w).trans (T.grad_add rfl c d).symm)⟩
  smul_mem' := by
    rintro r a ⟨u,⟨K,c⟩,k,e,h⟩
    refine ⟨r • u,⟨_,(r • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp c⟩,k.smul_left,?_,?_⟩
    · exact (Lp.coeFn_smul r _).trans (e.const_smul r)
    exact (Lp.coeFn_smul r _).trans ((h.const_smul r).trans (T.grad_smul rfl c r).symm)

/-- The closure of the compactly supported Lipschitz slope graph in the ambient space. -/
abbrev graph (T : Atlas X) := T.core.topologicalClosure
/-- The Hilbert space of pairs in the closed atlas slope graph. -/
abbrev Space (T : Atlas X) := ↥T.graph

instance (T : Atlas X) : CompleteSpace T.Space :=
  T.core.isClosed_topologicalClosure.completeSpace_coe

/-- Read either L² coordinate of a point in the closed slope graph. -/
def read (T : Atlas X) (j : Option Unit) : T.Space →L[ℝ] Lp ℝ 2 ℓ :=
  (PiLp.proj 2 (fun _ : Option Unit => Lp ℝ 2 ℓ) j).comp T.graph.subtypeL

/-- The slope coordinate of a point in the closed slope graph. -/
abbrev slopeL (T : Atlas X) := T.read (some ())

theorem seq (a : T.Space) : ∃ u : ℕ → T.Space,
    (∀ n, (u n).val ∈ T.core) ∧ Tendsto u atTop (𝓝 a) := by
  obtain ⟨w,m,t⟩ := mem_closure_iff_seq_limit.mp
    (show a.val ∈ closure (T.core : Set (Ambient X)) from a.property)
  exact ⟨fun n => ⟨w n,T.core.le_topologicalClosure (m n)⟩,m,tendsto_subtype_rng.mpr t⟩

/-- The length-measure form whose energy pairs the two atlas slopes. -/
def form (T : Atlas X) : FormData ℓ T.Space where
  j := T.read none
  energy := (innerSL ℝ).bilinearComp T.slopeL T.slopeL

theorem energy (a b : T.Space) : T.form.energy a b =
    inner ℝ (T.slopeL a) (T.slopeL b) := rfl

theorem energy_self (a : T.Space) : T.form.energy a a = ‖T.slopeL a‖ ^ 2 := by
  rw [energy,real_inner_self_eq_norm_sq]

theorem graph_norm (a : T.Space) :
    ‖a‖^2 = ‖T.form.j a‖^2 + T.form.energy a a := by
  rw [energy_self]
  change ‖a.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_unique]
  rfl

end Atlas
end Tree
end
end LiYau
