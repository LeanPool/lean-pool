/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartDirichlet

/-! # The ideal property for comparing the part flow with the ambient flow -/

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

include h
theorem pos_lift (a : F) :
    ∃ b : F, D.j b = Lp.posPart (D.j a) ∧ D.energy b b ≤ D.energy a a := by
  obtain ⟨b,e,k⟩ :=
    h.normal_contraction (fun x => max x 0) (max_eq_right le_rfl) Lp.lipschitzWith_pos_part a
  exact ⟨b,Lp.ext (e.trans (Lp.coeFn_posPart _).symm),k⟩

omit [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] in
theorem energy_sub_le (a b : F) :
    D.energy (a-b) (a-b) ≤ 2*(D.energy a a + D.energy b b) := by
  have i := h.nonneg (a+b)
  simp [map_add] at i
  simp [map_sub]
  linarith

theorem part_positive_core (ha : a ∈ D.partCore U)
    (e : ⇑(D.j b) =ᵐ[μ] g) (c : Continuous g) :
    ∃ v ∈ D.partCore U, D.j v = Lp.posPart (D.j a - Lp.posPart (D.j b)) ∧
      D.energy v v ≤ 2 * (D.energy a a + D.energy b b) := by
  obtain ⟨f,p,i,K,k,l,r⟩ := ha
  obtain ⟨w,j,u⟩ := h.pos_lift b
  obtain ⟨v,q,s⟩ := h.pos_lift (a-w)
  have m : D.energy v v ≤ 2 * (D.energy a a + D.energy b b) :=
    s.trans ((h.energy_sub_le _ _).trans (by linarith))
  rw [map_sub,j] at q
  refine ⟨v,?_,q,m⟩
  refine ⟨fun x => max (f x - max (g x) 0) 0,
    (p.sub (c.max continuous_const)).max continuous_const,?_,K,k,l,?_⟩
  · rw [q]
    filter_upwards [Lp.coeFn_posPart (D.j a - Lp.posPart (D.j b)),
      Lp.coeFn_sub (D.j a) (Lp.posPart (D.j b)),Lp.coeFn_posPart (D.j b),i,e] with x hx hy hz hi he
    rw [hx,hy,Pi.sub_apply,hz,hi,he]
  intro x hx
  dsimp only
  rw [r x hx,max_eq_right (sub_nonpos.mpr (le_max_right _ _))]

theorem part_positive (ha : a ∈ D.partSpace U) (hb : ∀ᵐ x ∂μ, 0 ≤ D.j b x) :
    ∃ v ∈ D.partSpace U, D.j v = Lp.posPart (D.j (a-b)) := by
  obtain ⟨u,i,l⟩ := part_seq ha
  obtain ⟨w,j⟩ := h.coreLift_seq b
  obtain ⟨v,e,_⟩ := h.pos_lift (a-b)
  choose z m q r using fun n =>
    h.part_positive_core (i n) (h.coreLift_ae (w n)) (w n).val.continuous
  refine ⟨v,h.part_limit (v := z) (fun n => partCore_le _ _ (m n)) ?_ ?_,e⟩
  · have y : D.j b = Lp.posPart (D.j b) := by
      apply Lp.ext
      filter_upwards [hb,Lp.coeFn_posPart (D.j b)] with x hx hy
      rw [hy,max_eq_left hx]
    rw [e,map_sub,y]
    have t := (D.j.continuous.tendsto a).comp l
    have s := (D.j.continuous.tendsto b).comp j
    exact (Lp.continuous_posPart.continuousAt.tendsto.comp
      (t.sub (Lp.continuous_posPart.continuousAt.tendsto.comp s))).congr (fun n => (q n).symm)
  have c : Continuous (fun x => D.energy x x) := by fun_prop
  have t := (((c.tendsto a).comp l).add ((c.tendsto b).comp j)).const_mul 2
  refine ⟨2 * (D.energy a a + D.energy b b) + 1,?_⟩
  exact (t.eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn => (r n).trans hn.le

end IsDirichlet
end
end LiYau.FormData
