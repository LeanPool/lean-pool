/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerBoundaries
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
/-!
# Actual plane rectangles bounded by two continuous graphs

Two everywhere ordered continuous real functions define an explicit plane
homeomorphism, preserving horizontal coordinates and taking the horizontal
unit strip to the region between their graphs. The image of a rectangle's
boundary is a compact separating set consisting of the two graph pieces
and their vertical end caps.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerGraphs

/-- The explicit plane homeomorphism between the unit strip and two ordered graphs. -/
def verticalHomeomorph (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, f p.1 + (g p.1 - f p.1) * p.2)
  invFun p := (p.1, (p.2 - f p.1) / (g p.1 - f p.1))
  left_inv p := by
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [ne_of_gt (sub_pos.mpr (hfg p.1))]
      ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [ne_of_gt (sub_pos.mpr (hfg p.1))]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_fst.prodMk
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact ne_of_gt (sub_pos.mpr (hfg p.1))

/-- The boundary frame of a rectangle with horizontal sides at heights zero and one. -/
def rectangleFrame (a b : ℝ) : Set (ℝ × ℝ) :=
  (Icc a b ×ˢ Icc (0 : ℝ) 1) \ (Ioo a b ×ˢ Ioo (0 : ℝ) 1)

/-- The frame is compact. -/
theorem isCompact_rectangleFrame (a b : ℝ) : IsCompact (rectangleFrame a b) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl

/-- A point of the frame lies on one of its four actual sides. -/
theorem mem_rectangleFrame_iff {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ rectangleFrame a b ↔ p.1 ∈ Icc a b ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.1 = a ∨ p.1 = b ∨ p.2 = 0 ∨ p.2 = 1) := by
  constructor
  · rintro ⟨⟨hx, hy⟩, hout⟩
    refine ⟨hx, hy, ?_⟩
    by_contra h
    push Not at h
    apply hout
    exact ⟨⟨lt_of_le_of_ne hx.1 h.1.symm, lt_of_le_of_ne hx.2 h.2.1⟩,
      ⟨lt_of_le_of_ne hy.1 h.2.2.1.symm, lt_of_le_of_ne hy.2 h.2.2.2⟩⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rintro ⟨hxi, hyi⟩
    rcases h with h | h | h | h <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- A nondegenerate rectangle frame separates its interior from its exterior. -/
theorem separatingSet_rectangleFrame {a b : ℝ} (hab : a < b) :
    MillerTheory.SeparatingSet (rectangleFrame a b) := by
  refine ⟨Ioo a b ×ˢ Ioo (0 : ℝ) 1, (Icc a b ×ˢ Icc (0 : ℝ) 1)ᶜ,
    isOpen_Ioo.prod isOpen_Ioo, (isClosed_Icc.prod isClosed_Icc).isOpen_compl,
    ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro p hp hn
    exact hn ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  · exact ⟨((a + b) / 2, 1 / 2), (by constructor <;> dsimp <;> linarith),
      by constructor <;> norm_num⟩
  · refine ⟨(a - 1, 0), ?_⟩
    intro h
    linarith [h.1.1]
  · ext p
    simp only [rectangleFrame, mem_union, mem_compl_iff, mem_sdiff]
    tauto

/-- A separating set remains separating under a homeomorphism. -/
theorem _root_.TopologyByExample.MillerTheory.SeparatingSet.image_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : Set X}
    (hF : MillerTheory.SeparatingSet F) (e : X ≃ₜ Y) : MillerTheory.SeparatingSet (e '' F) := by
  obtain ⟨U, V, hU, hV, hdis, hUne, hVne, hcover⟩ := hF
  refine ⟨e '' U, e '' V, e.isOpenMap _ hU, e.isOpenMap _ hV,
    hdis.image e.injective.injOn (subset_univ _) (subset_univ _), hUne.image e, hVne.image e, ?_⟩
  rw [← image_union, hcover]
  exact e.toEquiv.image_compl F

/-- The actual compact closed graph curve with vertical end caps. -/
def graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x) (a b : ℝ) : Set (ℝ × ℝ) :=
  verticalHomeomorph f g hfg '' rectangleFrame a b

/-- The graph curve is compact. -/
theorem isCompact_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x) (a b : ℝ) :
    IsCompact (graphCurve f g hfg a b) :=
  (isCompact_rectangleFrame a b).image (verticalHomeomorph f g hfg).continuous

/-- The actual graph curve separates the plane. -/
theorem separatingSet_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b : ℝ} (hab : a < b) : MillerTheory.SeparatingSet (graphCurve f g hfg a b) :=
  (separatingSet_rectangleFrame hab).image_homeomorph (verticalHomeomorph f g hfg)

/-- The lower graph belongs to the curve throughout the horizontal interval. -/
theorem lower_mem_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b x : ℝ} (hx : x ∈ Icc a b) : (x, f x) ∈ graphCurve f g hfg a b := by
  refine ⟨(x, 0), mem_rectangleFrame_iff.mpr ⟨hx, by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
  simp [verticalHomeomorph]

/-- The upper graph belongs to the curve throughout the horizontal interval. -/
theorem upper_mem_graphCurve (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b x : ℝ} (hx : x ∈ Icc a b) : (x, g x) ∈ graphCurve f g hfg a b := by
  refine ⟨(x, 1), mem_rectangleFrame_iff.mpr ⟨hx, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
  simp [verticalHomeomorph]

/-- The curve stays between its defining graphs and inside its horizontal interval. -/
theorem graphCurve_bounds (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b : ℝ} {p : ℝ × ℝ} (hp : p ∈ graphCurve f g hfg a b) :
    p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨hx, hy, _⟩ := mem_rectangleFrame_iff.mp hz
  refine ⟨hx, ?_⟩
  change f z.1 ≤ f z.1 + (g z.1 - f z.1) * z.2 ∧
    f z.1 + (g z.1 - f z.1) * z.2 ≤ g z.1
  have hgap := sub_pos.mpr (hfg z.1)
  constructor <;> nlinarith [mul_nonneg hgap.le hy.1,
    mul_nonneg hgap.le (sub_nonneg.mpr hy.2)]

/-- Away from the two caps, curve membership is exactly membership in one of its graphs. -/
theorem mem_graphCurve_iff_of_ne_caps (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b x y : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    (x, y) ∈ graphCurve f g hfg a b ↔ x ∈ Icc a b ∧ (y = f x ∨ y = g x) := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hx : p.1 = x := congrArg Prod.fst he
    have hy : f p.1 + (g p.1 - f p.1) * p.2 = y := congrArg Prod.snd he
    obtain ⟨hpx, _, hside⟩ := mem_rectangleFrame_iff.mp hp
    refine ⟨hx ▸ hpx, ?_⟩
    rcases hside with h | h | h | h
    · exact False.elim (hxa (hx.symm.trans h))
    · exact False.elim (hxb (hx.symm.trans h))
    · left
      simpa only [hx, h, mul_zero, add_zero] using hy.symm
    · right
      rw [hx, h] at hy
      linarith
  · rintro ⟨hx, rfl | rfl⟩
    · exact lower_mem_graphCurve f g hfg hx
    · exact upper_mem_graphCurve f g hfg hx

end TopologyByExample.MillerGraphs
