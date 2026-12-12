/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ZeroSetExtension

/-!
# Identifying the zero-set-filter compactification

The natural map to the existing Stone–Čech compactification is a homeomorphism.
Disjoint zero-sets are separated by a bounded continuous function, so distinct
maximal zero-set filters have distinct images.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace unitInterval
namespace TopologyByExample.ZeroSets

variable {X : Type*} [TopologicalSpace X]

/-- Disjoint zero-sets admit a continuous unit-interval separator. -/
theorem exists_separator {Z W : ZeroSet X} (hd : Disjoint (Z : Set X) (W : Set X)) :
    ∃ h : X → I, Continuous h ∧ EqOn h 0 (Z : Set X) ∧ EqOn h 1 (W : Set X) := by
  obtain ⟨f, hf, heZ⟩ := Z.property
  obtain ⟨g, hg, heW⟩ := W.property
  have hpos (x : X) : 0 < f x ^ 2 + g x ^ 2 := by
    have hne : f x ≠ 0 ∨ g x ≠ 0 := by
      by_contra hn
      push Not at hn
      exact disjoint_left.mp hd (by simpa only [← heZ, mem_preimage, mem_singleton_iff] using hn.1)
        (by simpa only [← heW, mem_preimage, mem_singleton_iff] using hn.2)
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  let h : X → I := fun x ↦ ⟨f x ^ 2 / (f x ^ 2 + g x ^ 2),
    ⟨div_nonneg (sq_nonneg _) (hpos x).le,
      (div_le_one (hpos x)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩⟩
  refine ⟨h, ((hf.pow 2).div ((hf.pow 2).add (hg.pow 2))
    (fun x ↦ (hpos x).ne')).subtype_mk _, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    have hfx : f x = 0 := by simpa only [← heZ, mem_preimage, mem_singleton_iff] using hx
    simp [h, hfx]
  · intro x hx
    apply Subtype.ext
    have hgx : g x = 0 := by simpa only [← heW, mem_preimage, mem_singleton_iff] using hx
    have hfx : f x ^ 2 ≠ 0 := by simpa only [hgx, ne_eq, zero_pow (by decide : 2 ≠ 0),
      add_zero] using (hpos x).ne'
    simp [h, hgx, hfx]

namespace ZUltrafilter

/-- The comparison with the canonical Stone–Čech compactification. -/
def toStoneCech (F : ZUltrafilter X) : StoneCech X := value stoneCechUnit F

/-- The comparison is continuous. -/
theorem continuous_toStoneCech : Continuous (toStoneCech : ZUltrafilter X → StoneCech X) :=
  continuous_value continuous_stoneCechUnit

/-- Point filters are sent to the canonical copy of the original space. -/
@[simp] theorem toStoneCech_pure (x : X) : toStoneCech (pure x) = stoneCechUnit x :=
  value_pure continuous_stoneCechUnit x

/-- Distinct maximal zero-set filters have distinct images in the compactification. -/
theorem toStoneCech_injective :
    Function.Injective (toStoneCech : ZUltrafilter X → StoneCech X) := by
  intro F G hFG
  apply Subtype.ext
  apply SetLike.ext
  intro Z
  suffices ∀ (F G : ZUltrafilter X), toStoneCech F = toStoneCech G →
      Z ∈ F.val → Z ∈ G.val by
    exact ⟨this F G hFG, this G F hFG.symm⟩
  intro F G hFG hZ
  by_contra hG
  obtain ⟨W, hW, hd⟩ := G.exists_disjoint_of_notMem hG
  obtain ⟨h, hh, hhZ, hhW⟩ := exists_separator hd
  let hbar : StoneCech X → I := stoneCechExtend hh
  have hc : Continuous hbar := continuous_stoneCechExtend hh
  have hzero : hbar (toStoneCech F) = 0 := by
    apply (isClosed_singleton.preimage hc).mem_of_tendsto (tendsto_value stoneCechUnit F)
    apply Filter.mem_of_superset ((F.mem_representingUltrafilter Z).mpr hZ)
    intro x hx
    change stoneCechExtend hh (stoneCechUnit x) = 0
    rw [stoneCechExtend_stoneCechUnit hh]
    exact hhZ hx
  have hone : hbar (toStoneCech G) = 1 := by
    apply (isClosed_singleton.preimage hc).mem_of_tendsto (tendsto_value stoneCechUnit G)
    apply Filter.mem_of_superset ((G.mem_representingUltrafilter W).mpr hW)
    intro x hx
    change stoneCechExtend hh (stoneCechUnit x) = 1
    rw [stoneCechExtend_stoneCechUnit hh]
    exact hhW hx
  exact zero_ne_one (hzero.symm.trans ((congrArg hbar hFG).trans hone))

/-- Every canonical compactification point comes from a maximal zero-set filter. -/
theorem toStoneCech_surjective :
    Function.Surjective (toStoneCech : ZUltrafilter X → StoneCech X) := by
  have hc : IsClosed (range (toStoneCech : ZUltrafilter X → StoneCech X)) :=
    (isCompact_range continuous_toStoneCech).isClosed
  have hs : range (stoneCechUnit : X → StoneCech X) ⊆ range toStoneCech := by
    rintro _ ⟨x, rfl⟩
    exact ⟨pure x, toStoneCech_pure x⟩
  intro p
  exact closure_minimal hs hc (denseRange_stoneCechUnit p)

/-- The zero-set-filter presentation is homeomorphic to the canonical compactification. -/
def stoneCechHomeomorph (X : Type*) [TopologicalSpace X] : ZUltrafilter X ≃ₜ StoneCech X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toStoneCech ⟨toStoneCech_injective, toStoneCech_surjective⟩)
    continuous_toStoneCech

/-- The identification preserves the specified inclusion of the original space. -/
@[simp] theorem stoneCechHomeomorph_pure (x : X) :
    stoneCechHomeomorph X (pure x) = stoneCechUnit x := toStoneCech_pure x

/-- The zero-set-filter topology is Hausdorff. -/
instance : T2Space (ZUltrafilter X) := (stoneCechHomeomorph X).symm.t2Space

/-- The zero-set-filter and evaluation-cube presentations agree, preserving inclusion. -/
def evaluationHomeomorph (X : Type*) [TopologicalSpace X] :
    ZUltrafilter X ≃ₜ StoneCechConstruction.EvaluationClosure X :=
  (stoneCechHomeomorph X).trans (StoneCechConstruction.evaluationClosureHomeomorph X)

/-- The comparison with the evaluation cube preserves the original point. -/
@[simp] theorem evaluationHomeomorph_pure (x : X) :
    evaluationHomeomorph X (pure x) = StoneCechConstruction.unit X x := by
  simp [evaluationHomeomorph]

/-- For a Tychonoff space, the point-filter map is a dense embedding. -/
theorem isDenseEmbedding_pure [T35Space X] : IsDenseEmbedding (pure : X → ZUltrafilter X) := by
  have he : (pure : X → ZUltrafilter X) = (stoneCechHomeomorph X).symm ∘ stoneCechUnit := by
    funext x
    apply (stoneCechHomeomorph X).injective
    simp
  rw [he]
  exact {
    toIsInducing := (stoneCechHomeomorph X).symm.isInducing.comp isInducing_stoneCechUnit
    injective := (stoneCechHomeomorph X).symm.injective.comp injective_stoneCechUnit_of_t35Space
    dense := (stoneCechHomeomorph X).symm.surjective.denseRange.comp
      denseRange_stoneCechUnit (stoneCechHomeomorph X).symm.continuous }

/-- Every continuous map into a compact Hausdorff space has a unique continuous extension. -/
theorem existsUnique_extension {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    ∃! g : ZUltrafilter X → Y, Continuous g ∧ g ∘ pure = f := by
  refine ⟨value f, ⟨continuous_value hf, funext (value_pure hf)⟩, ?_⟩
  intro g hg
  apply denseRange_pure.equalizer hg.1 (continuous_value hf)
  funext x
  exact (congrFun hg.2 x).trans (value_pure hf x).symm

end ZUltrafilter
end TopologyByExample.ZeroSets
