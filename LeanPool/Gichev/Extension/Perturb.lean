/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Table
public import LeanPool.Gichev.Gichev.Smooth

/-!
# Continuation of a regular root under a small perturbation
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

variable {X : Type} [TopologicalSpace X]

lemma tube {K : Set X} (hc : IsCompact K) {P : ℝ × X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ w in 𝓝 ((0 : ℝ), x), P w) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ K, P (e, x) := by
  have incl : ({0} : Set ℝ) ×ˢ K ⊆ _root_.interior {w | P w} := by
    rintro ⟨e, x⟩ ⟨he, hx⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U, V, hU, _, h0, hK, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior incl
  filter_upwards [hU.mem_nhds (h0 rfl)] with e he x hx
  exact interior_subset (hUV (show (e, x) ∈ U ×ˢ V from ⟨he, hK hx⟩))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ × E → E} {x : E}

/-- Partial derivative in the spatial variable of a parameter-dependent map. -/
def dx (f : ℝ × E → E) (p : ℝ × E) :=
  (fderiv ℝ f p).comp (.inr ℝ ℝ E)

lemma inv_of_ker {L : E →L[ℝ] E} (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible := by
  have a : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨a, (LinearMap.injective_iff_surjective).mp a⟩).toContinuousLinearEquiv, rfl⟩

lemma one_branch (hf : ContDiff ℝ 1 f) (z : f (0, x) = 0)
    (inv : (dx f (0, x)).IsInvertible) :
    ∃ φ : ℝ → E, Tendsto φ (𝓝 0) (𝓝 x) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), x), (f w = 0 ↔ φ w.1 = w.2) ∧ (dx f w).IsInvertible := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs := hf.contDiffAt (x:=(0, x))
  have D : Continuous (dx f) := (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  refine ⟨hs.implicitFunction one_ne_zero inv, ?_, ?_⟩
  · have t := (hs.contDiffAt_implicitFunction one_ne_zero inv).continuousAt.tendsto
    rw [hs.implicitFunction_apply_self one_ne_zero inv] at t
    exact t
  have h := hs.eventually_apply_eq_iff_implicitFunction one_ne_zero inv
  rw [z] at h
  exact h.and (D.continuousAt.tendsto.eventually inv.eventually_nhds)

end SplitRoots.Joint
end
