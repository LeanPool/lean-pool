/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Unitary.CongruenceLevel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of group theory (textbook or folklore).

This file: Cyclic subrepresentation of a vector; subrepresentation of smooth vectors. -/

@[expose] public section

namespace GRH

variable {G V} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The subspace V_y spanned by the translates ρ(g)y of the vector y. -/
abbrev cyclicSpan y := Submodule.span ℂ (.range (ρ · y))

lemma self_mem_cyclicSpan {ρ : Representation ℂ G V} {y} : y ∈ cyclicSpan ρ y :=
  Submodule.subset_span ⟨1, by simp⟩

lemma apply_mem_cyclicSpan {ρ : Representation ℂ G V} {y} g : ∀ x ∈ cyclicSpan ρ y,
  ρ g x ∈ cyclicSpan ρ y := Submodule.mapsTo_span fun _ ⟨h, _⟩ ↦ ⟨g * h, by simp [*]⟩

lemma compactMean_mem_cyclicSpan {ρ : Representation ℂ G V} {y} {K : Subgroup G} [TopologicalSpace
  G] [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace K] g {x} (h : x ∈ cyclicSpan ρ y) :
  compactMean ρ K (ρ g x) ∈ cyclicSpan ρ y :=
  (Submodule.ker_mkQ _).le (map_compactMean_of_const _ (by simp_all [apply_mem_cyclicSpan]))

/-- The submodule of vectors fixed by some neighbourhood of the identity. -/
def smoothVectorSubmodule [TopologicalSpace G] : Submodule ℂ V :=
    { carrier := {x | ∀ᶠ g in nhds (1 : G), ρ g x = x}
      add_mem' := fun hx hy ↦ (hx.and hy).mono fun g e ↦ by simp [e.1, e.2]
      zero_mem' := Filter.Eventually.of_forall fun g ↦ map_zero (ρ g)
      smul_mem' := fun c x hx ↦ hx.mono fun g hg ↦ by simp [hg] }

/-- The subrepresentation of ρ on its smooth vectors, those fixed by all g in some neighbourhood
of 1. -/
def smoothVectorRep [TopologicalSpace G] [IsTopologicalGroup G] :
    Representation ℂ G (smoothVectorSubmodule ρ) :=
  ρ.subrepresentation (smoothVectorSubmodule ρ) fun a x hx ↦ by
    have tends : Filter.Tendsto (fun g : G ↦ a⁻¹ * g * a) (nhds 1) (nhds 1) :=
      by simpa only [mul_one, inv_mul_cancel] using
        ((continuous_const_mul a⁻¹).mul_const a).tendsto (1 : G)
    filter_upwards [tends.eventually hx] with g fixed
    have commute : a * (a⁻¹ * g * a) = g * a := by group
    simpa only [← mul_apply_eq_comp, ← map_mul, commute] using congrArg (ρ a) fixed

instance [TopologicalSpace G] [IsTopologicalGroup G] : IsSmoothRep (smoothVectorRep ρ) :=
  ⟨fun x ↦ x.property.mono fun _ fixed ↦ Subtype.ext fixed⟩

end GRH
