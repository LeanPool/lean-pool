/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Theorems.SimpleClosedCurves

/-!
# Gluing two arcs to obtain a simple closed curve

Two injective paths with the same distinct endpoints and with no other common
point give a continuous injection of the circle. The construction uses the
quotient of a closed interval identifying its endpoints.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample

/-- A continuous closed loop injective on a half-open period parametrizes a simple closed curve. -/
theorem exists_circle_injection_of_period {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) (F : ℝ → X) (hF : ContinuousOn F (Icc 0 T))
    (hends : F 0 = F T) (hinj : InjOn F (Ico 0 T)) :
    ∃ f : C(Circle, X), Function.Injective f := by
  let : Fact (0 < T) := ⟨hT⟩
  let g : C(AddCircle T, X) :=
    ⟨AddCircle.liftIco T 0 F, AddCircle.liftIco_zero_continuous hends hF⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    apply hinj
    · simpa only [zero_add] using (AddCircle.equivIco T 0 x).property
    · simpa only [zero_add] using (AddCircle.equivIco T 0 y).property
    · exact hxy
  let e := AddCircle.homeomorphCircle (ne_of_gt hT)
  exact ⟨g.comp e.symm.asContinuousMap, hg.comp e.symm.injective⟩

/-- Follow the first arc, then the reverse of the second, with period two. -/
def twoArcLoop {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) (t : ℝ) : X :=
  if t ≤ 1 then p.extend t else q.extend (2 - t)

/-- The two arc parametrizations agree at their common endpoint. -/
theorem continuous_twoArcLoop {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) : Continuous (twoArcLoop p q) := by
  apply continuous_if_le continuous_id continuous_const p.continuous_extend.continuousOn
    (q.continuous_extend.comp (continuous_const.sub continuous_id)).continuousOn
  intro t ht
  change t = 1 at ht
  subst t
  norm_num

/-- The two-arc loop has equal endpoint values. -/
theorem twoArcLoop_ends {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) : twoArcLoop p q 0 = twoArcLoop p q 2 := by
  simp [twoArcLoop]

/-- Away from the common endpoints, the two injective arcs do not meet. -/
theorem twoArcLoop_cross_ne {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) (hq : Function.Injective q)
    (hinter : range p ∩ range q ⊆ {a, b}) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 1 2) : p.extend s ≠ q.extend (2 - t) := by
  intro he
  have hqt : 2 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [p.extend_apply hs, q.extend_apply hqt] at he
  have hmem := hinter ⟨mem_range_self ⟨s, hs⟩, ⟨⟨2 - t, hqt⟩, he.symm⟩⟩
  rcases mem_insert_iff.mp hmem with ha | hb
  · have hz : (⟨2 - t, hqt⟩ : I) = 0 := hq (he.symm.trans (ha.trans q.source.symm))
    have := congrArg Subtype.val hz
    change 2 - t = 0 at this
    linarith [ht.2]
  · have hb' : p ⟨s, hs⟩ = b := mem_singleton_iff.mp hb
    have hz : (⟨2 - t, hqt⟩ : I) = 1 := hq (he.symm.trans (hb'.trans q.target.symm))
    have := congrArg Subtype.val hz
    change 2 - t = 1 at this
    linarith [ht.1]

/-- Two arcs meeting only at their endpoints parametrize a circle. -/
theorem exists_circle_injection_of_two_arcs {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) (hp : Function.Injective p) (hq : Function.Injective q)
    (hinter : range p ∩ range q ⊆ {a, b}) :
    ∃ f : C(Circle, X), Function.Injective f := by
  apply exists_circle_injection_of_period (by norm_num : (0 : ℝ) < 2) (twoArcLoop p q)
    (continuous_twoArcLoop p q).continuousOn (twoArcLoop_ends p q)
  intro s hs t ht he
  by_cases hs1 : s ≤ 1 <;> by_cases ht1 : t ≤ 1
  · simp only [twoArcLoop, ite_eq_left hs1, ite_eq_left ht1] at he
    rw [p.extend_apply ⟨hs.1, hs1⟩, p.extend_apply ⟨ht.1, ht1⟩] at he
    exact congrArg Subtype.val (hp he)
  · exact False.elim (twoArcLoop_cross_ne p q hq hinter ⟨hs.1, hs1⟩
      ⟨lt_of_not_ge ht1, ht.2⟩ (by
        simpa only [twoArcLoop, ite_eq_left hs1, ite_eq_right ht1] using he))
  · exact False.elim (twoArcLoop_cross_ne p q hq hinter ⟨ht.1, ht1⟩
      ⟨lt_of_not_ge hs1, hs.2⟩ (by
        simpa only [twoArcLoop, ite_eq_right hs1, ite_eq_left ht1] using he.symm))
  · simp only [twoArcLoop, ite_eq_right hs1, ite_eq_right ht1] at he
    rw [q.extend_apply ⟨by linarith [hs.2], by linarith⟩,
      q.extend_apply ⟨by linarith [ht.2], by linarith⟩] at he
    have he' := congrArg Subtype.val (hq he)
    change 2 - s = 2 - t at he'
    linarith

end TopologyByExample
