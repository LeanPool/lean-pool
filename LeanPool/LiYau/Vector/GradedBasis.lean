/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedTriangular

/-! # A finite independent family of homogeneous bracket fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}

omit [Fintype κ] [Fintype ι] in
theorem finite_words [Finite ι] (n : ℕ) : {w : Word ι | w.length ≤ n}.Finite := by
  let _ := Fintype.ofFinite ι
  induction n with
  | zero =>
    apply finite_empty.subset
    intro w h
    exact (not_le.mpr (length_pos w) h).elim
  | succ n ih =>
    apply ((finite_range (Word.leaf (ι:=ι))).union
      ((ih.prod ih).image (fun p => Word.bracket p.1 p.2))).subset
    intro a h
    cases a with
    | leaf i => exact Or.inl (mem_range_self i)
    | bracket u w =>
      change u.length + w.length ≤ n+1 at h
      have := length_pos u
      have := length_pos w
      exact Or.inr ⟨(u,w),⟨show u.length ≤ n by omega,show w.length ≤ n by omega⟩,rfl⟩

/-- Bracket words whose coordinate fields form a basis of the span of all the word fields. -/
def BasisWords (V : ι → Field M Z) {β : Type*} (w : β → Word ι) :=
  LinearIndependent ℝ (fun i => coordinateWord V (w i)) ∧
    ∀ a, coordinateWord V a ∈ Submodule.span ℝ (range (fun i => coordinateWord V (w i)))

omit [Fintype ι] in
theorem basis [Finite ι] (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) :
    ∃ S : Set (Word ι), S.Finite ∧ BasisWords V (fun w : S => w.val) := by
  let _ := Fintype.ofFinite ι
  let T := {w : Word ι | w.length ≤ Finset.univ.sup σ}
  have e := linearIndepOn_empty ℝ (coordinateWord V)
  let S := e.extend (empty_subset T)
  refine ⟨S,(finite_words _).subset (e.extend_subset _),e.linearIndepOn_extend _,fun a => ?_⟩
  by_cases h : a ∈ T
  · have g := e.image_subset_span_image_extend (empty_subset T) (mem_image_of_mem _ h)
    have r : range (fun i : S => coordinateWord V i.val) = coordinateWord V '' S := by
      ext z
      simp
    rw [r]
    exact g
  rw [vanishing d j a (lt_of_not_ge h)]
  exact Submodule.zero_mem _

end Graded

end
end LiYau.VectorForm
