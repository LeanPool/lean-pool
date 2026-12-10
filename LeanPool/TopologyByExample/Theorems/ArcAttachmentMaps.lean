/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteArcAttachments

/-!
# Extending maps over an actual attached interval

A map on the old space and a path starting at its attachment point glue to
an actual continuous map on the attachment. If the old map and new arc are
injective and meet only at their common endpoint, the extension is injective.
The formulas retain both pieces exactly.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory.ArcAttachment

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [TopologicalSpace Y] (p : X) (f : C(X, Y)) (g : C(I, Y))

/-- The piecewise extension before bundling its continuity. -/
def extensionFun (z : Space p) : Y :=
  if height p z = 0 then f (projection p z) else g (height p z)

omit [T2Space X] [CompactSpace X] in
/-- The piecewise extension retains the old map. -/
theorem extensionFun_base (x : X) : extensionFun p f g (base p x) = f x := by
  simp [extensionFun, height, base, projection]

omit [T2Space X] [CompactSpace X] in
/-- The piecewise extension retains the new path when its endpoint agrees. -/
theorem extensionFun_arm (he : g 0 = f p) (t : I) : extensionFun p f g (arm p t) = g t := by
  by_cases ht : t = 0
  · subst t
    simpa only [arm_zero, extensionFun_base] using he.symm
  · simp [extensionFun, height, arm, ht]

/-- Agreement at the attachment point makes the extension continuous. -/
theorem continuous_extensionFun (he : g 0 = f p) : Continuous (extensionFun p f g) := by
  have hbase : ContinuousOn (extensionFun p f g) (range (base p)) := by
    apply ((f.continuous.comp (projection p).continuous).continuousOn).congr
    rintro z ⟨x, rfl⟩
    exact extensionFun_base p f g x
  have harm : ContinuousOn (extensionFun p f g) (range (arm p)) := by
    apply ((g.continuous.comp (height p).continuous).continuousOn).congr
    rintro z ⟨t, rfl⟩
    exact extensionFun_arm p f g he t
  apply continuousOn_univ.mp
  rw [← range_base_union_range_arm p]
  exact hbase.union_of_isClosed harm (isClosedEmbedding_base p).isClosed_range
    (isClosedEmbedding_arm p).isClosed_range

/-- The actual continuous extension across the new interval. -/
def extend (he : g 0 = f p) : C(Space p, Y) :=
  ⟨extensionFun p f g, continuous_extensionFun p f g he⟩

/-- The continuous extension agrees exactly with the old map. -/
theorem extend_base (he : g 0 = f p) (x : X) : extend p f g he (base p x) = f x :=
  extensionFun_base p f g x

/-- The continuous extension agrees exactly with the new path. -/
theorem extend_arm (he : g 0 = f p) (t : I) : extend p f g he (arm p t) = g t :=
  extensionFun_arm p f g he t

/-- The range of the extension is exactly the union of its two prescribed ranges. -/
theorem range_extend (he : g 0 = f p) : range (extend p f g he) = range f ∪ range g := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ∈ range (base p) ∪ range (arm p) := range_base_union_range_arm p ▸ mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · rw [extend_base]
      exact Or.inl (mem_range_self x)
    · rw [extend_arm]
      exact Or.inr (mem_range_self t)
  · rintro (⟨x, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨base p x, extend_base p f g he x⟩
    · exact ⟨arm p t, extend_arm p f g he t⟩

/-- Gluing an injective old map to a disjoint new arc gives an injective extension. -/
theorem injective_extend (he : g 0 = f p) (hf : Function.Injective f)
    (hg : Function.Injective g) (hinter : range f ∩ range g ⊆ {f p}) :
    Function.Injective (extend p f g he) := by
  have hcross (x : X) (t : I) (hxt : f x = g t) : base p x = arm p t := by
    have hxf : f x = f p := mem_singleton_iff.mp (hinter
      ⟨mem_range_self x, t, hxt.symm⟩)
    have hx : x = p := hf hxf
    have ht : t = 0 := hg (hxt.symm.trans (hxf.trans he.symm))
    rw [hx, ht, arm_zero]
  intro z w hzw
  have hz : z ∈ range (base p) ∪ range (arm p) := range_base_union_range_arm p ▸ mem_univ z
  have hw : w ∈ range (base p) ∪ range (arm p) := range_base_union_range_arm p ▸ mem_univ w
  rcases hz with ⟨x, rfl⟩ | ⟨t, rfl⟩
  · rcases hw with ⟨y, rfl⟩ | ⟨u, rfl⟩
    · rw [extend_base, extend_base] at hzw
      exact congrArg (base p) (hf hzw)
    · rw [extend_base, extend_arm] at hzw
      exact hcross x u hzw
  · rcases hw with ⟨y, rfl⟩ | ⟨u, rfl⟩
    · rw [extend_arm, extend_base] at hzw
      exact (hcross y t hzw.symm).symm
    · rw [extend_arm, extend_arm] at hzw
      exact congrArg (arm p) (hg hzw)

end TopologyByExample.DendriteTheory.ArcAttachment
