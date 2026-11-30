/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth chart on an injective open domain

Source: the local inverse construction in Mathlib's inverse function theorem;
the gluing step in `G11A_RegularTubeConstruction`, step 8, expands source §2.4,
lines 269–280. No flow or global inverse is assumed.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- An injective smooth map with invertible derivative throughout an open set is an
actual smooth open partial homeomorphism on that exact set.

Proof: the inverse function theorem supplies a local chart at each point. The images of
open subsets are open, since each image point belongs to the image of its local chart
restricted to that subset. The injective map therefore defines an open partial homeomorphism.
At every point of its target, the inverse function regularity theorem proves smoothness
of its actual inverse. Source: Mathlib's inverse function theorem and G11A, step 8.
-/
theorem smoothInjectiveChart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (D : Set E) (hD : IsOpen D) (hinj : InjOn f D)
    (hf : ContDiffOn ℝ ∞ f D)
    (hd : ∀ x ∈ D, ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph E F, e.source = D ∧ (e : E → F) = f ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  classical
  have hopen : IsOpenMap (D.domRestrict f) := by
    intro S hS
    let T : Set E := Subtype.val '' S
    have hT : IsOpen T := hD.isOpenMap_subtype_val S hS
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨A, hA⟩ := hd x x.property
    have hfx := hf.contDiffAt (hD.mem_nhds x.property)
    let c := hfx.toOpenPartialHomeomorph f hA (by simp)
    have hxc : (x : E) ∈ c.source := hfx.mem_toOpenPartialHomeomorph_source hA (by simp)
    have ho : IsOpen (c '' (c.source ∩ T)) :=
      c.isOpen_image_of_subset_source (c.open_source.inter hT) inter_subset_left
    have hm : f x ∈ c '' (c.source ∩ T) := ⟨x, ⟨hxc, ⟨x, hx, rfl⟩⟩, rfl⟩
    refine Filter.mem_of_superset (ho.mem_nhds hm) ?_
    rintro _ ⟨z, ⟨_, w, hw, hwz⟩, rfl⟩
    exact ⟨w, hw, by change f w = f z; rw [hwz]⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv f D) hf.continuousOn hopen hD
  refine ⟨e, rfl, rfl, hf, ?_⟩
  intro y hy
  have hx : e.symm y ∈ D := e.map_target hy
  obtain ⟨A, hA⟩ := hd (e.symm y) hx
  exact (e.contDiffAt_symm hy hA (hf.contDiffAt (hD.mem_nhds hx))).contDiffWithinAt

end Hilbert16
