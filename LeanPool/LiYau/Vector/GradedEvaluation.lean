/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedBasis

/-! # Coordinates on the span of bracket fields -/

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
variable {β : Type*} [Fintype β] {w : β → Word ι}
local notation "P" => (β → ℝ)
local notation "J" => 𝓘(ℝ,β → ℝ)
/-- The degree of an element of the word basis. -/
def degrees (w : β → Word ι) (i : β) := (w i).length


/-- The linear combination of coordinate fields with the prescribed word basis coefficients. -/
def field (V : ι → Field M Z) (w : β → Word ι) : P →ₗ[ℝ] (Z → Z) :=
  Fintype.linearCombination ℝ (fun i => coordinateWord V (w i))

omit [Fintype ι] in
theorem field_apply (x : P) (y : Z) :
    field V w x y = ∑ i, x i • coordinateWord V (w i) y := by
  simp [field,Fintype.linearCombination_apply,Finset.sum_apply]

omit [Fintype ι] in
theorem field_smooth (V : ι → Field M Z) (w : β → Word ι) :
    ContDiff ℝ ∞ (fun z : P × Z => field V w z.1 z.2) := by
  simp only [field_apply]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ (fun _ : β => ℝ) i).comp contDiff_fst).smul
    ((smooth V (w i)).comp contDiff_snd)

omit [Fintype ι] in
theorem field_triangular (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) (w : β → Word ι) (x : P) :
    Triangular σ (field V w x) := by
  intro i y z h
  simp only [field_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [(order d (w k)).triangular j (smooth V _) (length_pos _) i y z h]

omit [Fintype ι] in
theorem field_scale (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (w : β → Word ι) (a : ℝ) (p : 0 < a) (x : P) (y : Z) :
    anisotropic σ a p (field V w x y) =
      field V w (anisotropic (degrees w) a p x) (anisotropic σ a p y) := by
  rw [field_apply,field_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,order d (w i) a p,anisotropic_apply,degrees,smul_smul,mul_comm]

namespace BasisWords
variable (b : BasisWords V w)
include b
omit [Fintype ι] in
theorem injective : Function.Injective (field V w) :=
  b.1.fintypeLinearCombination_injective

omit [Fintype ι] in
theorem repr (u : Word ι) : ∃ x : P, field V w x = coordinateWord V u := by
  obtain ⟨x,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (b.2 u)
  exact ⟨x,by rw [field,Fintype.linearCombination_apply];exact h⟩

/-- The coordinate vector of a bracket word in the chosen basis. -/
def coeff (b : BasisWords V w) (u : Word ι) : P := (b.repr u).choose

omit [Fintype ι] in
theorem recover (u : Word ι) : field V w (b.coeff u) = coordinateWord V u :=
  (b.repr u).choose_spec
end BasisWords

end Graded

end
end LiYau.VectorForm
