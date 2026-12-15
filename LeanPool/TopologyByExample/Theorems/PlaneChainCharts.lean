/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PlaneChains
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.MulAction

/-!
# Plane charts for finite-chain refinements

A continuous real function can be drawn as the horizontal coordinate of a
plane homeomorphism. The second coordinate records the original parameter,
so repeated horizontal traversals do not cause self-intersections. The chart
fixes both endpoints when the function does.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set NNReal

namespace TopologyByExample.PseudoArcChains

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transport an open chain by a homeomorphism. -/
def OpenChain.map (C : OpenChain X) (h : X ≃ₜ Y) : OpenChain Y where
  length := C.length
  length_pos := C.length_pos
  link i := h '' C.link i
  isOpen_link i := h.isOpenMap _ (C.isOpen_link i)
  inter_nonempty i j := by
    rw [← image_inter h.injective, image_nonempty]
    exact C.inter_nonempty i j

/-- Transport commutes with the union of a chain. -/
theorem OpenChain.support_map (C : OpenChain X) (h : X ≃ₜ Y) :
    (C.map h).support = h '' C.support := by
  simp only [support, map, image_iUnion]

/-- Successive transports agree with transport by the composite homeomorphism. -/
theorem OpenChain.map_map {Z : Type*} [TopologicalSpace Z]
    (C : OpenChain X) (h : X ≃ₜ Y) (g : Y ≃ₜ Z) :
    (C.map h).map g = C.map (h.trans g) := by
  cases C
  simp only [map]
  congr 1
  funext i
  exact image_image g h _

/-- Homeomorphisms preserve closure refinement. -/
theorem OpenChain.ClosureRefines.map {D C : OpenChain X}
    (hDC : D.ClosureRefines C) (h : X ≃ₜ Y) : (D.map h).ClosureRefines (C.map h) := by
  intro j
  obtain ⟨i, hi⟩ := hDC j
  refine ⟨i, ?_⟩
  change closure (h '' D.link j) ⊆ h '' C.link i
  rw [← h.image_closure]
  exact image_mono hi

/-- Lipschitz charts transfer strict mesh bounds with a positive constant. -/
theorem OpenChain.HasMesh.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {C : OpenChain X} {ε : ℝ} (hmesh : C.HasMesh ε) (h : X ≃ₜ Y)
    {K : ℝ≥0} (hK : 0 < K) (hlip : LipschitzWith K h) :
    (C.map h).HasMesh (K * ε) := by
  rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hlip.dist_le_mul x y).trans_lt
    (mul_lt_mul_of_pos_left (hmesh i x hx y hy) (by exact_mod_cast hK))

/-- A plane chart that realizes a prescribed horizontal traversal. -/
def traversalChart (p : ℝ → ℝ) (hp : Continuous p) (ε : ℝ) (hε : ε ≠ 0) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (p z.1 + z.2, ε * (z.1 - p z.1 - z.2))
  invFun z := (z.1 + z.2 / ε, z.1 - p (z.1 + z.2 / ε))
  left_inv := by
    rintro ⟨t, s⟩
    have ht : p t + s + ε * (t - p t - s) / ε = t := by
      field_simp
      ring
    simp only [ht, Prod.mk.injEq]
    exact ⟨trivial, by ring⟩
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      field_simp
      ring
  continuous_toFun := ((hp.comp continuous_fst).add continuous_snd).prodMk
    (continuous_const.mul ((continuous_fst.sub (hp.comp continuous_fst)).sub continuous_snd))
  continuous_invFun := (continuous_fst.add (continuous_snd.div_const ε)).prodMk
    (continuous_fst.sub (hp.comp (continuous_fst.add (continuous_snd.div_const ε))))

/-- A traversal fixing zero gives a chart fixing the left endpoint. -/
@[simp] theorem traversalChart_zero (p : ℝ → ℝ) (hp : Continuous p)
    {ε : ℝ} (hε : ε ≠ 0) (hp₀ : p 0 = 0) :
    traversalChart p hp ε hε (0, 0) = (0, 0) := by
  simp [traversalChart, hp₀]

/-- A traversal fixing one gives a chart fixing the right endpoint. -/
@[simp] theorem traversalChart_one (p : ℝ → ℝ) (hp : Continuous p)
    {ε : ℝ} (hε : ε ≠ 0) (hp₁ : p 1 = 1) :
    traversalChart p hp ε hε (1, 0) = (1, 0) := by
  simp [traversalChart, hp₁]

/-- The central arc of the chart follows the given traversal horizontally. -/
theorem traversalChart_axis (p : ℝ → ℝ) (hp : Continuous p)
    {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    traversalChart p hp ε hε (t, 0) = (p t, ε * (t - p t)) := by
  simp [traversalChart]

/-- A Lipschitz horizontal traversal yields a Lipschitz plane chart. -/
theorem lipschitz_traversalChart (p : ℝ → ℝ) (hp : Continuous p)
    {K : ℝ≥0} (hK : LipschitzWith K p) {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzWith (max (K + 1) (‖ε‖₊ * (1 + K + 1))) (traversalChart p hp ε hε) := by
  have hfirst : LipschitzWith K (fun z : ℝ × ℝ ↦ p z.1) := by
    simpa only [mul_one, Function.comp_def] using hK.comp LipschitzWith.prod_fst
  have hx := hfirst.add LipschitzWith.prod_snd
  have hy := (lipschitzWith_smul ε).comp
    ((LipschitzWith.prod_fst.sub hfirst).sub LipschitzWith.prod_snd)
  exact hx.prodMk hy

/-- A bounded traversal gives a thin tube around the unit interval. -/
theorem traversalChart_mem_tube (p : ℝ → ℝ) (hp : Continuous p)
    {ε η t s : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1)
    (hpt : p t ∈ Icc (0 : ℝ) 1) (hs : |s| < η) :
    let z := traversalChart p hp ε hε.ne' (t, s)
    z.1 ∈ Ioo (-η) (1 + η) ∧ |z.2| < ε * (1 + η) := by
  dsimp [traversalChart]
  have hs' := abs_lt.mp hs
  constructor
  · constructor <;> linarith [ht.1, ht.2, hpt.1, hpt.2, hs'.1, hs'.2]
  · rw [abs_mul, abs_of_pos hε]
    apply mul_lt_mul_of_pos_left _ hε
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2, hpt.1, hpt.2, hs'.1, hs'.2]

end TopologyByExample.PseudoArcChains
