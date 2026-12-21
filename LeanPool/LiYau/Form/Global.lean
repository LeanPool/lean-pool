/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Orbit

/-! # A canonical L² version of a global finite-energy weak solution -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {I : Set ℝ} {u : ℝ → X → ℝ} {a b : ℝ}

/-- Global in space, locally square integrable in time in the form norm. -/
def GlobalEnergy (D : FormData μ F) (I : Set ℝ) (u : ℝ → X → ℝ) : Prop :=
  ∀ c d, Icc c d ⊆ I → ∃ f, D.Lift u (Icc c d) univ f

omit [CompleteSpace F] in
theorem Weak.globalEnergy [CompactSpace X] (hw : D.Weak I univ u) : D.GlobalEnergy I u := by
  intro c d hi
  obtain ⟨f,l,_⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hi univ isOpen_univ
    isClosed_closure.isCompact (subset_univ _)
  exact ⟨f,l⟩

namespace IsDirichlet
variable (h : D.IsDirichlet)

/-- A continuous L² representative of a solution that follows the heat semigroup. -/
structure Orbit (h : D.IsDirichlet) (I : Set ℝ) (u : ℝ → X → ℝ) (v : ℝ → Lp ℝ 2 μ) : Prop where
  cont : ContinuousOn v I
  agrees : ∀ᵐ t ∂volume, t ∈ I → ⇑(v t) =ᵐ[μ] u t
  orbit : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → v b = h.heat (b-a) (v a)

variable [LocallyCompactSpace X]

include h in
omit [CompleteSpace F] in
theorem global_equation (hw : D.Weak I univ u) (hi : Icc a b ⊆ I) {f : ℝ → F}
    (l : D.Lift u (Icc a b) univ f) : D.Equation (Icc a b) univ f := by
  intro ζ hζ hs φ hφ
  obtain ⟨K,hk,_,k⟩ := hφ
  obtain ⟨V,hv,m,n⟩ := exists_isOpen_superset_and_isCompact_closure hk
  obtain ⟨g,p,q⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hi V hv n (subset_univ _)
  have r : D.Lift u (Icc a b) V f := by
    refine ⟨l.1,?_⟩
    filter_upwards [l.2] with s e j
    filter_upwards [e j] with x y _
    exact y (mem_univ _)
  exact q.changeLift h.locality hv p r ζ hζ hs φ ⟨K,hk,m,k⟩

theorem weak_window (hw : D.Weak I univ u) (z : D.GlobalEnergy I u) (hi : Icc a b ⊆ I) :
    ∃ v, h.Orbit (Ioo a b) u v := by
  obtain ⟨f,l⟩ := z a b hi
  obtain ⟨v,c,e,k⟩ := h.equation_orbit l.1 (h.global_equation hw hi l)
  refine ⟨v,c,?_,fun _ x _ y i => k _ _ x.1 i y.2⟩
  filter_upwards [l.2,e] with t m j ht
  rw [j ht]
  exact (m (Ioo_subset_Icc_self ht)).mono fun x hx => hx (mem_univ x)

variable {h} {v w : ℝ → Lp ℝ 2 μ} {J : Set ℝ}

omit [LocallyCompactSpace X] in
theorem Orbit.eq (hv : h.Orbit I u v) (hw : h.Orbit J u w)
    (hi : IsOpen I) (hj : IsOpen J) : EqOn v w (I ∩ J) := by
  have p := hi.inter hj
  apply Measure.eqOn_of_ae_eq (μ := volume) _ (hv.cont.mono inter_subset_left)
    (hw.cont.mono inter_subset_right) (by rw [p.interior_eq]; exact subset_closure)
  filter_upwards [ae_restrict_of_ae hv.agrees,ae_restrict_of_ae hw.agrees,
    ae_restrict_mem p.measurableSet] with t i j ht
  exact Lp.ext ((i ht.1).trans (j ht.2).symm)

variable (h)

private lemma orbit_window (hi : IsOpen I) (hc : OrdConnected I) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c d : ℝ, Icc c d ⊆ I ∧ c < a ∧ b < d := by
  obtain ⟨c,r,h,k,l⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ha)
  obtain ⟨s,d,j,m,n⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds hb)
  rw [← mem_interior_iff_mem_nhds,interior_Icc] at k m
  exact ⟨c,d,hc.out (l (left_mem_Icc.mpr (h.1.trans h.2)))
    (n (right_mem_Icc.mpr (j.1.trans j.2))),k.1,m.2⟩

theorem global_orbit (hi : IsOpen I) (hc : OrdConnected I) (hw : D.Weak I univ u)
    (z : D.GlobalEnergy I u) : ∃ v, h.Orbit I u v := by
  have q (t : I) : ∃ (W : Set ℝ) (v : ℝ → Lp ℝ 2 μ), IsOpen W ∧ t.val ∈ W ∧ h.Orbit W u v := by
    obtain ⟨c,d,l,i,j⟩ := orbit_window hi hc t.property t.property
    obtain ⟨v,p⟩ := h.weak_window hw z l
    exact ⟨_,v,isOpen_Ioo,⟨i,j⟩,p⟩
  choose W g o m p using q
  classical
  let V := fun t => if ht : t ∈ I then g ⟨t,ht⟩ t else 0
  have e (t : ℝ) (ht : t ∈ I) {s : ℝ → Lp ℝ 2 μ} {A : Set ℝ} (oa : IsOpen A)
      (k : h.Orbit A u s) (i : t ∈ A) : V t = s t := by
    rw [show V t = g ⟨t,ht⟩ t from dite_eq_left ht]
    exact (p ⟨t,ht⟩).eq k (o _) oa ⟨m _,i⟩
  refine ⟨V,?_,?_,?_⟩
  · intro t ht
    let i : I := ⟨t,ht⟩
    apply ContinuousAt.continuousWithinAt
    apply ((p i).cont.continuousAt ((o i).mem_nhds (m i))).congr
    filter_upwards [hi.mem_nhds ht,(o i).mem_nhds (m i)] with s hs k
    exact (e s hs (o i) (p i) k).symm
  · obtain ⟨R,hr,cover⟩ := (IsLindelof.of_coe (s := I)).elim_countable_subcover W o
      (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,m _⟩)
    have l : ∀ᵐ t ∂volume, ∀ i ∈ R, t ∈ W i → ⇑(g i t) =ᵐ[μ] u t :=
      (ae_ball_iff hr).mpr fun i _ => (p i).agrees
    filter_upwards [l] with t y ht
    obtain ⟨i,k,j⟩ := mem_iUnion₂.mp (cover ht)
    rw [e t ht (o i) (p i) j]
    exact y i k j
  intro a ha b hb hab
  obtain ⟨c,d,l,i,j⟩ := orbit_window hi hc ha hb
  obtain ⟨w,k⟩ := h.weak_window hw z l
  have A : a ∈ Ioo c d := ⟨i,hab.trans_lt j⟩
  have B : b ∈ Ioo c d := ⟨i.trans_le hab,j⟩
  rw [e a ha isOpen_Ioo k A,e b hb isOpen_Ioo k B]
  exact k.orbit a A b B hab

theorem compact_orbit [CompactSpace X] (hi : IsOpen I) (hc : OrdConnected I)
    (hw : D.Weak I univ u) : ∃ v, h.Orbit I u v :=
  h.global_orbit hi hc hw hw.globalEnergy

end IsDirichlet
end
end LiYau.FormData
