/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.LeftForm

/-! # It suffices to translate functions in a dense form core -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

omit [SecondCountableTopology X]
include h

theorem leftForm_of_dense {S : Set F} (k : Dense S)
    (i : ∀ z : X, ∀ u ∈ S, ∃ v, D.j v = leftL2 z (D.j u) ∧ D.energy v v ≤ D.energy u u) :
    LeftForm D := by
  have l (z : X) (u : F) (t : ℝ) (ht : 0 < t) :
      h.loss t (leftL2 z (D.j u)) / t ≤ D.energy u u := by
    have c : Continuous (fun a => leftL2 z (D.j a)) :=
      (leftL2 z).continuous.comp D.j.continuous
    have d : Continuous (fun a => h.loss t (leftL2 z (D.j a)) / t) :=
      ((c.norm.pow 2).sub (((h.heatMap t).continuous.comp c).inner c)).div_const t
    have e : Continuous (fun a => D.energy a a) := by
      have E (a : F) : D.energy a a = ‖a‖^2 - ‖D.j a‖^2 := by rw [h.graph]; ring
      simp_rw [E]
      fun_prop
    apply closure_minimal _ (isClosed_le d e) (k u)
    intro a ha
    obtain ⟨v,j,r⟩ := i z a ha
    change h.loss t (leftL2 z (D.j a)) / t ≤ D.energy a a
    rw [← j]
    exact (h.loss_bound v ht).trans r
  have g (z : X) (u v : F) (e : D.j v = leftL2 z (D.j u)) : D.energy v v ≤ D.energy u u := by
    apply le_of_tendsto (h.loss_limit v)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [e]
    exact l z u t ht
  intro z a
  obtain ⟨b,e⟩ := (h.loss_bounded_iff (leftL2 z (D.j a))).mp
    ⟨D.energy a a, eventually_mem_nhdsWithin.mono fun t ht => l z a t ht⟩
  refine ⟨b,e,le_antisymm (g z a b e) (g z⁻¹ b a ?_)⟩
  rw [e]
  simpa only [inv_inv] using (leftL2_inverse z⁻¹ (D.j a)).symm

end
end LiYau.FormData.IsDirichlet
