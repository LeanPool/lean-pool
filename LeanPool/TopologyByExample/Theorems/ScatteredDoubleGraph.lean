/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOneDoubledEndpoint
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts

/-!
# The union of two graphs coinciding on a zero set

This subspace of a product has two closed sheets projecting homeomorphically onto the
base. A clopen set separating the two lifts of a point gives a clopen neighbourhood
of the point inside the cozero set of the defining function.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace
namespace TopologyByExample.DoubleGraph
variable {X : Type*} [TopologicalSpace X]

/-- Union of the zero graph with the graph of a continuous real function. -/
abbrev Space (f : C(X, ℝ)) := {z : X × ℝ // z.2 = 0 ∨ z.2 = f z.1}

variable (f : C(X, ℝ))

/-- Inclusion of the zero graph. -/
def lower (x : X) : Space f := ⟨(x,0), Or.inl rfl⟩

/-- Inclusion of the given graph. -/
def upper (x : X) : Space f := ⟨(x,f x), Or.inr rfl⟩

/-- Projection onto the domain of the function. -/
def proj (z : Space f) : X := z.val.1

theorem continuous_proj : Continuous (proj f) := continuous_fst.comp continuous_subtype_val

theorem continuous_lower : Continuous (lower f) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem continuous_upper : Continuous (upper f) :=
  (continuous_id.prodMk f.continuous).subtype_mk _

instance [Nonempty X] : Nonempty (Space f) := Nonempty.map (lower f) inferInstance

theorem isClosedEmbedding_lower : IsClosedEmbedding (lower f) := by
  refine ⟨Function.LeftInverse.isEmbedding
    (show Function.LeftInverse (proj f) (lower f) from fun _ ↦ rfl)
    (continuous_proj f) (continuous_lower f), ?_⟩
  have e : range (lower f) = (fun z : Space f ↦ z.val.2) ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hz
      exact ⟨proj f z, Subtype.ext (Prod.ext rfl (Eq.symm hz))⟩
  rw [e]
  exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

theorem isClosedEmbedding_upper : IsClosedEmbedding (upper f) := by
  refine ⟨Function.LeftInverse.isEmbedding
    (show Function.LeftInverse (proj f) (upper f) from fun _ ↦ rfl)
    (continuous_proj f) (continuous_upper f), ?_⟩
  have e : range (upper f) = {z : Space f | z.val.2 = f (proj f z)} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hz
      exact ⟨proj f z, Subtype.ext (Prod.ext rfl (Eq.symm hz))⟩
  rw [e]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) (f.continuous.comp
    (continuous_proj f))

instance [T1Space X] [ScatteredSpace X] : ScatteredSpace (Space f) :=
  scatteredSpace_of_continuous_of_finite_preimage (continuous_proj f) fun x ↦ by
    refine ((finite_singleton (lower f x)).insert (upper f x)).subset ?_
    rintro ⟨⟨s, t⟩, h | h⟩ hx
    · have hs : s = x := hx
      subst x
      exact Or.inr (Subtype.ext (Prod.ext rfl h))
    · have hs : s = x := hx
      subst x
      exact Or.inl (Subtype.ext (Prod.ext rfl h))

/-- The two sheets form a finite closed cover. -/
instance [CountablyMetacompactSpace X] : CountablyMetacompactSpace (Space f) := by
  let S : ℕ → Set (Space f) := fun n ↦ n.casesOn (range (lower f)) fun _ ↦ range (upper f)
  apply countablyMetacompactSpace_of_countable_closed_cover S
  · intro n
    cases n with
    | zero => exact (isClosedEmbedding_lower f).isClosed_range
    | succ n => exact (isClosedEmbedding_upper f).isClosed_range
  · apply eq_univ_of_forall
    rintro ⟨⟨x,y⟩, h | h⟩
    · exact mem_iUnion.mpr ⟨0, x, Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact mem_iUnion.mpr ⟨1, x, Subtype.ext (Prod.ext rfl h.symm)⟩
  · intro n
    cases n with
    | zero => exact (Homeomorph.countablyMetacompactSpace_iff
        (isClosedEmbedding_lower f).isEmbedding.toHomeomorph).mp inferInstance
    | succ n => exact (Homeomorph.countablyMetacompactSpace_iff
        (isClosedEmbedding_upper f).isEmbedding.toHomeomorph).mp inferInstance

/-- In the absence of a clopen neighbourhood in the cozero set, the two lifts of a
point cannot be clopen-separated. -/
theorem not_totallySeparatedSpace {p : X} (hp : f p ≠ 0)
    (h : ∀ U : Set X, IsClopen U → p ∈ U → U ⊆ {x | f x ≠ 0} → False) :
    ¬TotallySeparatedSpace (Space f) := by
  intro ht
  have hne : upper f p ≠ lower f p := fun he ↦ hp (congrArg (fun z : Space f ↦ z.val.2) he)
  obtain ⟨C, hC, hu, hl⟩ := totallySeparatedSpace_iff_exists_isClopen.mp ht hne
  apply h _ ((hC.preimage (continuous_upper f)).inter (hC.preimage (continuous_lower f)).compl)
    ⟨hu,hl⟩
  intro x hx he
  have e : upper f x = lower f x := Subtype.ext (Prod.ext rfl he)
  have hux : upper f x ∈ C := hx.1
  exact hx.2 (e ▸ hux : lower f x ∈ C)

end TopologyByExample.DoubleGraph
