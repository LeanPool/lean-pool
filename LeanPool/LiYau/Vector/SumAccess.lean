/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketAccessible
public import LeanPool.LiYau.Vector.PatchBalls
public import LeanPool.LiYau.Vector.CutoffRank

/-! # Local accessibility from either summand of a system -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

variable {β : Type*} [Fintype ι] [Fintype β] {W : ι ⊕ β → Field 𝓘(ℝ, E) E}

/-- The smooth constant fields determined by the given family of vectors. -/
def constantFrame (D : β → E) (i : β) : Field J E :=
  ⟨fun _ => D i,contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

omit [Fintype β] [FiniteDimensional ℝ E] in
theorem constantFrame_flows (D : β → E) : LocalFlows (constantFrame D) := by
  intro i x
  let F : ℝ × E → E := fun p => p.2 + p.1 • D i
  have c : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) J) J ∞ F :=
    contMDiff_snd.add (contMDiff_fst.smul contMDiff_const)
  refine ⟨F,fun y => by simp [F],Eventually.of_forall fun p => ⟨c p,?_⟩⟩
  have d : HasDerivAt (fun t => p.2 + t • D i) (D i) p.1 := by
    simpa using ((hasDerivAt_id' p.1).smul_const (D i)).const_add p.2
  exact d.hasFDerivAt.hasMFDerivAt

theorem constantFrame_accessible (D : β → E) (b : Submodule.span ℝ (range D) = ⊤) :
    Accessible (constantFrame D) := by
  apply (constantFrame_flows D).accessible
  intro x
  apply rank_of_scaled_frame id D b one_ne_zero
  intro i
  rw [one_smul]
  rfl

theorem accessible_sum (a : Accessible V) (D : β → E)
    (b : Submodule.span ℝ (range D) = ⊤)
    (h : ∀ x, (∀ᶠ z in 𝓝 x, ∀ i, (W (.inl i)).val z = (V i).val z) ∨
      (∀ᶠ z in 𝓝 x, ∀ j, coordinateWord W (.leaf (.inr j)) z = D j)) :
    Accessible W := by
  intro x r p
  rcases h x with l|l
  · obtain ⟨U,u,o,i⟩ := _root_.mem_nhds_iff.mp l
    obtain ⟨s,q,k⟩ := a.separate o i
    filter_upwards [a x _ (lt_min p q)] with y j
    obtain ⟨t,m,v⟩ := j
    refine ⟨t,m.trans_le (min_le_left _ _),v.transfer (U:=U) ?_ ?_⟩
    · exact fun z t w g => k z (w.lower.trans_lt (g.trans_lt (m.trans_le (min_le_right _ _))))
    intro γ z f α g w
    have e : ∀ i, (W (.inl i)).val (γ z) = (V i).val (γ z) := u f
    refine ⟨Sum.elim α (fun _ => 0),by simpa [Fintype.sum_sum_type] using g,?_⟩
    simpa [Velocity,Fintype.sum_sum_type,e] using w
  have c := constantFrame_accessible D b
  obtain ⟨U,u,o,i⟩ := _root_.mem_nhds_iff.mp l
  obtain ⟨s,q,k⟩ := c.separate o i
  filter_upwards [c x _ (lt_min p q)] with y j
  obtain ⟨t,m,v⟩ := j
  refine ⟨t,m.trans_le (min_le_left _ _),v.transfer (U:=U) ?_ ?_⟩
  · exact fun z t w g => k z (w.lower.trans_lt (g.trans_lt (m.trans_le (min_le_right _ _))))
  intro γ z f α g w
  have e : ∀ j, (W (.inr j)).val (γ z) = (constantFrame D j).val (γ z) := fun j => u f j
  refine ⟨Sum.elim (fun _ => 0) α,by simpa [Fintype.sum_sum_type] using g,?_⟩
  simpa [Velocity,Fintype.sum_sum_type,e] using w

end
end LiYau.VectorForm
