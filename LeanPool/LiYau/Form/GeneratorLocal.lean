/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartDuhamel

/-! # The generator on representatives, with the sign L = −A -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}


/-- A form-domain representative whose operator image is the negative Laplacian. -/
def Laplacian (D : FormData μ F) (f g : X → ℝ) : Prop :=
  ∃ (a : F) (v : Lp ℝ 2 μ), ⇑(D.j a) =ᵐ[μ] f ∧ ⇑v =ᵐ[μ] g ∧ D.HasOperator (D.j a) (-v)

omit [MetricSpace X] in
theorem GeneratorBound.laplacian {C : ℝ} (l : D.GeneratorBound f C) :
    ∃ g, D.Laplacian f g ∧ Measurable g ∧ ∀ᵐ x ∂μ, |g x| ≤ C := by
  obtain ⟨_,_,u,e,⟨a,rfl,k⟩,b⟩ := l
  refine ⟨⇑(-u),⟨a,-u,e,EventuallyEq.rfl,by rw [neg_neg]; exact ⟨a,rfl,k⟩⟩,
    (Lp.stronglyMeasurable _).measurable,?_⟩
  filter_upwards [Lp.coeFn_neg u,b] with x hx hy
  rwa [hx,Pi.neg_apply,abs_neg]

namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
include h

theorem test_separate (o : IsOpen U) {v : Lp ℝ 2 μ}
    (j : ∀ a ∈ D.partCore U, inner ℝ v (D.j a) = 0) : ∀ᵐ x ∂μ.restrict U, v x = 0 := by
  let w := cutL2 o.measurableSet v
  have i (a : D.partSpace U) : inner ℝ w ((D.part o.measurableSet).j a) = 0 := by
    change inner ℝ w (cutL2 o.measurableSet (D.j a.val)) = 0
    unfold w
    rw [cutL2_inner o.measurableSet v _ (part_zero a.property)]
    obtain ⟨p,q,l⟩ := part_seq a.property
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner ((D.j.continuous.tendsto a.val).comp l)) tendsto_const_nhds
    exact Eventually.of_forall fun n => j _ (q n)
  have e : inner ℝ w w = 0 := by
    apply closure_minimal (s := range (D.part o.measurableSet).j)
      (t := {x | inner ℝ w x = 0}) _ (isClosed_eq (continuous_const.inner continuous_id)
        continuous_const) (h.part_dense o w)
    rintro _ ⟨a,rfl⟩
    exact i a
  have z : cutL2 o.measurableSet v = 0 := inner_self_eq_zero.mp e
  have r := cutL2_ae o.measurableSet v
  rw [z] at r
  exact (ae_restrict_iff_subtype o.measurableSet).mpr
    (r.symm.trans (Lp.coeFn_zero _ _ _))

theorem laplacian_local (l : D.Laplacian f g) (o : IsOpen U) {c : ℝ} (j : ∀ x ∈ U, f x = c) :
    ∀ᵐ x ∂μ.restrict U, g x = 0 := by
  obtain ⟨a,v,e,b,w,i,k⟩ := l
  have q : ∀ᵐ x ∂μ.restrict U, v x = 0 := by
    apply h.test_separate o
    intro z hz
    obtain ⟨_,_,r,K,m,n,y⟩ := hz
    have t : D.Test U z := ⟨K,m,n,r.mono fun x hx hy => hx.trans (y x hy)⟩
    have u := h.stronglyLocal U o z t a c (e.mono fun x hx hy => hx.trans (j x hy))
    rw [← h.injective i,k,inner_neg_left,neg_eq_zero] at u
    exact u
  filter_upwards [q,ae_restrict_of_ae b] with x hx hy
  exact hy.symm.trans hx

end IsDirichlet
end
end LiYau.FormData
