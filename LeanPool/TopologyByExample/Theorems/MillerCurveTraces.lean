/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerAvoidingCurves
public import LeanPool.TopologyByExample.Theorems.MillerGraphCircles

/-!
# Exact dense traces and projected avoidance on the constructed curves

The two dense graph traces give density on the entire part of the curve
over the chosen Cantor window. If a closed plane set misses the prescribed
trace, the projection of its intersection with the curve is nowhere dense
in that window: it is the union of the two closed graph preimages. This is
the precise projection property used in the fresh-point Baire argument.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerGraphs

/-- Dense exact trace on a graph gives ambient closure at every point of that graph. -/
theorem graph_mem_closure_trace {C : Set ℝ} (T : Set (C × ℝ))
    (f : C(ℝ, ℝ)) (hT : Dense {x : C | (x, f x) ∈ T})
    (J : Set (ℝ × ℝ)) (hJ : ∀ x : C, ((x : ℝ), f x) ∈ J) (x : C) :
    ((x : ℝ), f x) ∈ closure (((fun p : C × ℝ ↦ ((p.1 : ℝ), p.2)) '' T) ∩ J) := by
  have hc : Continuous (fun z : C ↦ ((z : ℝ), f z)) :=
    continuous_subtype_val.prodMk (f.continuous.comp continuous_subtype_val)
  apply closure_mono (s := (fun z : C ↦ ((z : ℝ), f z)) '' {z : C | (z, f z) ∈ T}) _
    (mem_closure_image hc.continuousAt (hT x))
  rintro p ⟨z, hz, rfl⟩
  exact ⟨⟨(z, f z), hz, rfl⟩, hJ z⟩

/-- Both exact graph traces together are dense on the curve over the full Cantor window. -/
theorem graphCurve_subset_closure_trace {C : Set ℝ} (T : Set (C × ℝ))
    (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x) {a b : ℝ} (hCab : C ⊆ Ioo a b)
    (hf : Dense {x : C | (x, f x) ∈ T}) (hg : Dense {x : C | (x, g x) ∈ T}) :
    graphCurve f g hfg a b ∩ (C ×ˢ univ) ⊆
      closure (((fun p : C × ℝ ↦ ((p.1 : ℝ), p.2)) '' T) ∩ graphCurve f g hfg a b) := by
  rintro ⟨x, y⟩ ⟨hpJ, hx, _⟩
  have hxab := hCab hx
  have hcase := ((mem_graphCurve_iff_of_ne_caps f g hfg
    (ne_of_gt hxab.1) (ne_of_lt hxab.2)).mp hpJ).2
  change y = f x ∨ y = g x at hcase
  rcases hcase with rfl | rfl
  · exact graph_mem_closure_trace T f hf _ (fun z ↦ lower_mem_graphCurve f g hfg
      ⟨(hCab z.property).1.le, (hCab z.property).2.le⟩) ⟨x, hx⟩
  · exact graph_mem_closure_trace T g hg _ (fun z ↦ upper_mem_graphCurve f g hfg
      ⟨(hCab z.property).1.le, (hCab z.property).2.le⟩) ⟨x, hx⟩

/-- The curve's intersection with a closed set missing its trace has nowhere-dense projection. -/
theorem isNowhereDense_curve_projection {C : Set ℝ} (T : Set (C × ℝ))
    (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x) {a b : ℝ} (hCab : C ⊆ Ioo a b)
    (hf : Dense {x : C | (x, f x) ∈ T}) (hg : Dense {x : C | (x, g x) ∈ T})
    {R : Set (ℝ × ℝ)} (hR : IsClosed R) (hRT : ∀ p ∈ T, ((p.1 : ℝ), p.2) ∉ R) :
    IsNowhereDense {x : C | ∃ y : ℝ, ((x : ℝ), y) ∈ graphCurve f g hfg a b ∩ R} := by
  let ι : C × ℝ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ), p.2)
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hd : Disjoint (ι ⁻¹' R) T := disjoint_left.mpr fun p hpR hpT ↦ hRT p hpT hpR
  have hfc := isNowhereDense_graph_preimage (f.restrict C) hf (hR.preimage hι) hd
  have hgc := isNowhereDense_graph_preimage (g.restrict C) hg (hR.preimage hι) hd
  have he : {x : C | ∃ y : ℝ, ((x : ℝ), y) ∈ graphCurve f g hfg a b ∩ R} =
      ((fun x : C ↦ ((x : ℝ), f x)) ⁻¹' R) ∪
        ((fun x : C ↦ ((x : ℝ), g x)) ⁻¹' R) := by
    ext x
    constructor
    · rintro ⟨y, hyJ, hyR⟩
      have hxab := hCab x.property
      rcases ((mem_graphCurve_iff_of_ne_caps f g hfg
        (ne_of_gt hxab.1) (ne_of_lt hxab.2)).mp hyJ).2 with rfl | rfl
      · exact Or.inl hyR
      · exact Or.inr hyR
    · rintro (hfR | hgR)
      · exact ⟨f x, lower_mem_graphCurve f g hfg
          ⟨(hCab x.property).1.le, (hCab x.property).2.le⟩, hfR⟩
      · exact ⟨g x, upper_mem_graphCurve f g hfg
          ⟨(hCab x.property).1.le, (hCab x.property).2.le⟩, hgR⟩
  rw [he]
  exact hfc.union hgc

end TopologyByExample.MillerGraphs
