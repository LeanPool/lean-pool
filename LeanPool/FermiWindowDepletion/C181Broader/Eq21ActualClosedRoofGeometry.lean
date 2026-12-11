/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq21 Actual Closed Roof Geometry -/

public section
noncomputable section
open Set
open scoped Pointwise

namespace C181Broader

/-- Appendix A.4's literal nonnegative closed hypograph: take the
closure of the filled fibers above the interior, not an arbitrarily
chosen boundary extension of the limiting monic roof. -/
@[expose] def eq21ActualClosedRoof {d : ℕ} (F : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    Set ((Fin d → ℝ) × ℝ) :=
  closure {q | q.1 ∈ interior F ∧ 0 ≤ q.2 ∧ q.2 ≤ g q.1}

/-- The actual nonnegative roof contains its whole base at height zero,
including boundary points by closure rather than assigning boundary values. -/
theorem eq21_actual_closed_roof_zero_floor {d : ℕ} (F : Set (Fin d → ℝ))
    (hF : IsClosed F) (hc : Convex ℝ F) (hi : (interior F).Nonempty)
    (g : (Fin d → ℝ) → ℝ) (hn : ∀ x ∈ interior F, 0 ≤ g x) :
    F ×ˢ ({0} : Set ℝ) ⊆ eq21ActualClosedRoof F g := by
  have hSub : (fun x : Fin d → ℝ => (x, (0 : ℝ))) '' interior F ⊆
      {q : (Fin d → ℝ) × ℝ | q.1 ∈ interior F ∧ 0 ≤ q.2 ∧ q.2 ≤ g q.1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, le_rfl, hn x hx⟩
  have hClos : closure (interior F) = F :=
    (hc.closure_interior_eq_closure_of_nonempty_interior hi).trans hF.closure_eq
  have hImage : (fun x : Fin d → ℝ => (x, (0 : ℝ))) '' closure (interior F) ⊆
      eq21ActualClosedRoof F g :=
    (image_closure_subset_closure_image (continuous_id.prodMk continuous_const)).trans
      (closure_mono hSub)
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht₀ : t = 0 := ht
  subst t
  exact hImage ⟨x, hClos.symm ▸ hx, rfl⟩

/-- Vertical projection is exactly the original whole compact body,
not merely the open base used in the directional limiting process. -/
theorem eq21_actual_closed_roof_projection {d : ℕ} (F : Set (Fin d → ℝ))
    (hF : IsClosed F) (hc : Convex ℝ F) (hi : (interior F).Nonempty)
    (g : (Fin d → ℝ) → ℝ) (hn : ∀ x ∈ interior F, 0 ≤ g x) :
    Prod.fst '' eq21ActualClosedRoof F g = F := by
  apply Set.Subset.antisymm
  · have hBase : eq21ActualClosedRoof F g ⊆ Prod.fst ⁻¹' F :=
      closure_minimal (fun q h => show q.1 ∈ F from interior_subset h.1) (hF.preimage
        continuous_fst)
    rintro _ ⟨q, hq, rfl⟩
    exact hBase hq
  · intro x hx
    exact ⟨(x, 0), eq21_actual_closed_roof_zero_floor F hF hc hi g hn ⟨hx, rfl⟩, rfl⟩

/-- Concavity of the actual directional roof produces convexity of its
closed hypograph, preserving the nonnegative lower side. -/
theorem eq21_actual_closed_roof_convex {d : ℕ} (F : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) (hg : ConcaveOn ℝ (interior F) g) :
    Convex ℝ (eq21ActualClosedRoof F g) := by
  unfold eq21ActualClosedRoof
  apply Convex.closure
  intro x hx y hy a b ha hb hab
  exact ⟨hg.1 hx.1 hy.1 ha hb hab,
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
    (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2 hb)).trans (hg.2 hx.1 hy.1 ha hb hab)⟩

/-- An actual pointwise height bound gives the exact compact bounding
cylinder, without modifying the roof at any interior or boundary point. -/
theorem eq21_actual_closed_roof_in_cylinder {d : ℕ} (F : Set (Fin d → ℝ)) (hF : IsClosed F)
    (g : (Fin d → ℝ) → ℝ) (U : ℝ) (hU : ∀ x ∈ interior F, g x ≤ U) :
    eq21ActualClosedRoof F g ⊆ F ×ˢ Icc 0 U :=
  closure_minimal (fun _ h => ⟨interior_subset h.1, h.2.1, h.2.2.trans (hU _ h.1)⟩)
    (hF.prod isClosed_Icc)

/-- The literal vertical-only stretch in Appendix A.4; its horizontal
coordinate never changes with s. -/
@[expose] def eq21ActualVerticalStretch {d : ℕ} (c : ℝ) (K : Set ((Fin d → ℝ) × ℝ)) :
    Set ((Fin d → ℝ) × ℝ) :=
  (fun q => (q.1, c * q.2)) '' K

theorem eq21_actual_vertical_stretch_projection {d : ℕ} (c : ℝ)
    (K : Set ((Fin d → ℝ) × ℝ)) :
    Prod.fst '' eq21ActualVerticalStretch c K = Prod.fst '' K := by
  rw [eq21ActualVerticalStretch, Set.image_image]

/-- The same height stretch on all three genuine roofs retains the
Minkowski inclusion. -/
theorem eq21_actual_vertical_stretch_add_subset {d : ℕ} (c : ℝ)
    (K L W : Set ((Fin d → ℝ) × ℝ)) (h : K + L ⊆ W) :
    eq21ActualVerticalStretch c K + eq21ActualVerticalStretch c L ⊆ eq21ActualVerticalStretch c W
      := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨x + y, h (add_mem_add hx hy), Prod.ext rfl (mul_add c x.2 y.2)⟩

/-- A positive ambient homothety of two roofs descends to the literal
same-ratio positive homothety of their original horizontal projections. -/
theorem eq21_actual_roof_homothety_projects {d : ℕ} (K L : Set ((Fin d → ℝ) × ℝ))
    (F G : Set (Fin d → ℝ)) (hK : Prod.fst '' K = F) (hL : Prod.fst '' L = G)
    {b : ℝ} (hb : 0 < b) (v : (Fin d → ℝ) × ℝ)
    (h : L = (fun q => b • q + v) '' K) :
    ∃ (t : Fin d → ℝ) (r : ℝ), 0 < r ∧ G = (fun p => r • p + t) '' F := by
  refine ⟨v.1, b, hb, ?_⟩
  rw [← hL, h, ← hK, Set.image_image, Set.image_image]
  rfl

end C181Broader
