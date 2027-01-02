/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CircleTheorem

/-!
# The degree threshold for common zeros outside finite unions of circles
-/

@[expose] public section

noncomputable section
namespace Conic
open MvPolynomial
theorem Circular.cover {S : Set Vec} (h : Circular S) :
    ∃ P : Finset (Vec × ℝ), (∀ p ∈ P, p.1 ≠ 0) ∧
      ∀ z ∈ S, ∃ p ∈ P, eval z (lin p.1) = p.2 := by
  classical
  obtain ⟨T, B, ⟨A, ha, hn, hs⟩, hb, rfl⟩ := h
  let L : Vec → Vec × ℝ := fun z => (basis 0, z 0)
  let P := ha.union (hb.image L)
  refine ⟨P.toFinset, ?_, ?_⟩
  · intro p hp
    rcases P.mem_toFinset.mp hp with he|⟨z, _, rfl⟩
    · exact hn p he
    · exact basis_ne 0
  · rintro z (h|h)
    · obtain ⟨a, ha', eq⟩ := ((hs z).mp h).2
      exact ⟨a, P.mem_toFinset.mpr (Or.inl ha'), eq⟩
    · exact ⟨L z, P.mem_toFinset.mpr (Or.inr ⟨z, h, rfl⟩), basis_value z 0⟩

theorem circles_iff (n : ℕ) :
    (∀ f g : Form, f.IsHomogeneous n → g.IsHomogeneous n →
      lap f = 0 → lap g = 0 → LinearIndependent ℝ ![f, g] → Circular (zeroSet f g)) ↔ n ≤ 4 := by
  refine ⟨?_, (threshold n).1⟩
  intro h
  by_contra! hn
  obtain ⟨f, g, hf, hg, h₁, h₂, hi, avoid⟩ := (threshold n).2 hn
  obtain ⟨P, hP, hC⟩ := (h f g hf hg h₁ h₂ hi).cover
  obtain ⟨z, hz, he⟩ := avoid P hP
  obtain ⟨p, hp, e⟩ := hC z hz
  exact he p hp e

end Conic
end
