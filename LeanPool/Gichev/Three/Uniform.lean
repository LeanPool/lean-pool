/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Separate

/-!
# Uniform control of the perturbation parameter
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

/-- The compact interval from -1 to 1 used for each of the three spatial parameters. -/
def box := Set.Icc (-1 : ℝ) 1
theorem uniform {n m : ℕ} (h : n ≠ m) :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ t ∈ box, ∀ R ∈ box, ∀ x ∈ box, safe n m (e, t, R, x) := by
  let K := box ×ˢ box ×ˢ box
  have Kc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have incl : ({0} : Set ℝ) ×ˢ K ⊆ _root_.interior {w | safe n m w} := by
    rintro ⟨e, t, R, x⟩ ⟨he, _⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr (near h t R x)
  obtain ⟨U, V, hU, _, h0, hK, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton Kc isOpen_interior incl
  have ex : ∀ᶠ e in 𝓝[≠] (0 : ℝ), e ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h0 rfl))
  obtain ⟨e, he, hne⟩ := (ex.and self_mem_nhdsWithin).exists
  exact ⟨e, hne, fun t ht R hR x hx =>
    interior_subset (hUV (show (e, t, R, x) ∈ U ×ˢ V from ⟨he, hK ⟨ht, hR, hx⟩⟩))⟩
end SplitRoots
