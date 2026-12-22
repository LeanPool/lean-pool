/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.MassPoint
public import LeanPool.LiYau.Operator.Smooth

/-! # Smooth evaluation in the dual of the Banach space of solutions -/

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
variable [ν.IsAddHaarMeasure] (o : IsOpen O)
  (b : ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Rank T X K)
local notation "W" => solutions ν O T X q
include o b

theorem evaluation_at {x : E} (i : x ∈ O) :
    ∃ L : (W) →L[ℝ] ℝ, ∀ v : W, ∀ g : E → ℝ, (⇑v.val =ᵐ[ν.restrict O] g) →
      ContinuousAt g x → L v = g x := by
  obtain ⟨C,c⟩ := point_control (ν:=ν) (q:=q) o b i
  choose F a d using fun v : W => solution_rep o b v
  have e (v : W) (g : E → ℝ) (l : ⇑v.val =ᵐ[ν.restrict O] g) (p : ContinuousAt g x) :
      F v x = g x := by
    have r : ⇑(0 : W).val =ᵐ[ν.restrict O] (F v - g) := by
      filter_upwards [a v,l,ae_restrict_of_ae (Lp.coeFn_zero ℝ 1 ν)] with y hy hz hw
      change ((0:H) : E → ℝ) y = _
      rw [hw,Pi.sub_apply,← hy,← hz,sub_self]
      rfl
    have t := c 0 _ r ((d v x i).continuousAt.sub p)
    simpa [sub_eq_zero] using t
  let L : (W) →ₗ[ℝ] ℝ := {
    toFun := fun v => F v x
    map_add' := by
      intro v u
      apply e (v+u) (F v + F u) _ ((d v x i).continuousAt.add (d u x i).continuousAt)
      exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add v.val u.val)) ((a v).add (a u))
    map_smul' := by
      intro t v
      apply e (t • v) (t • F v) _ (continuousAt_const.smul (d v x i).continuousAt)
      exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_smul t v.val)) ((a v).const_smul t) }
  exact ⟨L.mkContinuous C (fun v => c v _ (a v) (d v x i).continuousAt),e⟩

theorem evaluation :
    ∃ L : E → (W) →L[ℝ] ℝ, ContDiffOn ℝ ∞ L O ∧
      ∀ x ∈ O, ∀ v : W, ∀ g : E → ℝ, (⇑v.val =ᵐ[ν.restrict O] g) →
        ContinuousAt g x → L x v = g x := by
  classical
  let L : E → (W) →L[ℝ] ℝ := fun x => if i : x ∈ O then (evaluation_at o b i).choose else 0
  have h (x : E) (i : x ∈ O) : ∀ v : W, ∀ g : E → ℝ, (⇑v.val =ᵐ[ν.restrict O] g) →
        ContinuousAt g x → L x v = g x := by
    simp only [L,dite_eq_left i]
    exact (evaluation_at o b i).choose_spec
  let _ : CompleteSpace (W) := completeSpace_coe_iff_isComplete.mpr
    (solutions_closed ν O T X q).isComplete
  refine ⟨L,OperatorSmooth.smooth o ?_,h⟩
  intro v
  obtain ⟨g,a,c⟩ := solution_rep o b v
  exact (show ContDiffOn ℝ ∞ g O from fun x i => (c x i).contDiffWithinAt).congr
    fun x i => h x i v g a (c x i).continuousAt

end
end LiYau.Subelliptic.Localizer
