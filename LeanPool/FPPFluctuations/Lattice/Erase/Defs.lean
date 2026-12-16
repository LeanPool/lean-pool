/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs

/-! The coordinates replaced in a square and the endpoint regions for contact erasure. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance Set

/-- The internal edges of the test square, including edges outside the strip. -/
def apertureTestEdges (Cs : ℝ) (p : Vertex 1) (R : ℝ) : Set (Edge 1) :=
  {e | ∀ z ∈ (e : Sym2 (Vertex 1)), InTestSquare Cs p R z}

/-- Replace exactly the coordinates in S by fresh coordinates. -/
noncomputable def apertureRefill (S : Set (Edge 1)) (ω fresh : Config 1) : Config 1 := by
  classical
  exact fun e => if e ∈ S then fresh e else ω e

/-- Starting configurations covered by the replacement argument. The endpoints a,b
are the interval endpoints in the ordered-family case and the sources in the singleton case. -/
def ApertureOrderedStarts (K : StripCompetition) (a b : ℤ) : Prop :=
  a ≤ b ∧
    ((K.I₁ = Finset.Icc a b ∧ K.I₂ = K.I₁ ∧
      StrictMonoOn (fun i => K.G₁ i - K.G₂ i) (↑K.I₁ : Set ℤ)) ∨
      (a < b ∧ K.I₁ = {a} ∧ K.I₂ = {b}))

/-- The two endpoint regions for erasure. -/
def apertureEraseEnd (a b : ℤ) (L R : ℝ) (p : Vertex 1) : Prop :=
  ‖point p - point (vtx 0 a)‖ ≤ L * R ∨ ‖point p - point (vtx 0 b)‖ ≤ L * R

theorem apertureRefill_apply_mem (S : Set (Edge 1)) (ω fresh : Config 1) {e : Edge 1}
    (he : e ∈ S) : apertureRefill S ω fresh e = fresh e := by
  classical
  simp [apertureRefill, he]

theorem apertureRefill_apply_notMem (S : Set (Edge 1)) (ω fresh : Config 1) {e : Edge 1}
    (he : e ∉ S) : apertureRefill S ω fresh e = ω e := by
  classical
  simp [apertureRefill, he]

theorem apertureOrderedStarts_nonempty {K : StripCompetition} {a b : ℤ}
    (h : ApertureOrderedStarts K a b) : K.I₁.Nonempty ∧ K.I₂.Nonempty := by
  rcases h with ⟨hab, ⟨h₁, h₂, _⟩ | ⟨_, h₁, h₂⟩⟩
  · have hs : K.I₁.Nonempty := ⟨a, h₁ ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
    exact ⟨hs, h₂ ▸ hs⟩
  · rw [h₁, h₂]
    exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩

end FPPLattice
