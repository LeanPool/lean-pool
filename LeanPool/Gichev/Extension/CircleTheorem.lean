/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.LowThree
public import LeanPool.Gichev.Extension.Degenerate
public import LeanPool.Gichev.Extension.MovingCones

/-!
# Common curves of two independent spherical harmonics
-/

@[expose] public section

/-! The two parts of the circle theorem for real homogeneous harmonic forms
    on the unit sphere. No finiteness assumption enters either part. -/
noncomputable section
namespace Conic
open MvPolynomial
open Niven (Q)

theorem low_four {n : ℕ} (hn : n ≤ 4) {f g : Form}
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hf' : lap f = 0) (hg' : lap g = 0) (h : LinearIndependent ℝ ![f, g]) :
    Circular (zeroSet f g) := by
  rcases reduce_low hn hf hg hf' hg' h with hx|⟨_, w, u, v, hw, hu, hv, wn, hi, ef, eg, fin, split⟩
  · exact hx
  refine ⟨_, _, ?_, fin, split⟩
  obtain ⟨e, a, b, c, ho, eq⟩ := diagonalize hw
  apply rotate_sections ho
  rw [eq]
  have nn : Q a b c ≠ 0 := by
    intro hz; rw [←eq] at hz
    exact wn (rotate_inj ho (hz.trans (map_zero _).symm))
  apply diagonal_sections nn
  subst f g
  have hh := rotate_lap ho hf'
  have hh' := rotate_lap ho hg'
  rw [eq] at hh hh'
  exact exclude_simple (rotate_hom e hu) (rotate_hom e hv) hh hh' (rotate_indep ho hi)

theorem threshold (n : ℕ) :
    (n ≤ 4 → ∀ f g : Form, f.IsHomogeneous n → g.IsHomogeneous n →
      lap f = 0 → lap g = 0 → LinearIndependent ℝ ![f, g] → Circular (zeroSet f g)) ∧
    (5 ≤ n → ∃ f g : Form, f.IsHomogeneous n ∧ g.IsHomogeneous n ∧ lap f = 0 ∧ lap g = 0 ∧
      LinearIndependent ℝ ![f, g] ∧ ∀ P : Finset (Vec × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
      ∃ z ∈ zeroSet f g, ∀ p ∈ P, eval z (lin p.1) ≠ p.2) := by
  refine ⟨fun hn _ _ hf hg hf' hg' h => low_four hn hf hg hf' hg' h, ?_⟩
  intro hn
  obtain ⟨f, g, hf, hg, hf', hg', hi, h⟩ := Niven.all_degrees hn
  refine ⟨_, _, hf, hg, hf', hg', hi, ?_⟩
  intro P hp
  obtain ⟨z, hz, h₁, h₂, hnz⟩ := h P hp
  exact ⟨z, ⟨hz, h₁, h₂⟩, fun p h' => by rw [lin_eval]; exact hnz p h'⟩
end Conic
end
