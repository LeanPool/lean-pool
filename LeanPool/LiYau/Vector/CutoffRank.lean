/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.UniformRank

/-! # Locality of iterated brackets and rank for systems extended by cutoffs -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

variable {α β : Type*} {W : α → Field 𝓘(ℝ, E) E} {x : E}

/-- Relabel the leaves of a bracket word and preserve its bracket structure. -/
def Word.relabel (a : ι → α) : Word ι → Word α
  | .leaf i => .leaf (a i)
  | .bracket u w => .bracket (u.relabel a) (w.relabel a)

theorem Word.locality (a : ι → α) (h : ∀ i, (V i).val =ᶠ[𝓝 x] (W (a i)).val)
    (w : Word ι) : (w.eval V).val =ᶠ[𝓝 x] ((w.relabel a).eval W).val := by
  induction w with
  | leaf i => exact h i
  | bracket u w i j => exact i.mlieBracket_vectorField j

theorem BracketRank.locality (b : BracketRank V x) (a : ι → α)
    (h : ∀ i, (V i).val =ᶠ[𝓝 x] (W (a i)).val) : BracketRank W x := by
  obtain ⟨w,j⟩ := b
  refine ⟨fun i => (w i).relabel a,?_⟩
  have e : (fun i => (((w i).relabel a).eval W).val x) =
      fun i => ((w i).eval V).val x := funext fun i => ((w i).locality a h).eq_of_nhds.symm
  rw [e]
  exact j

theorem rank_of_scaled_frame (a : β → α) (D : β → E)
    (d : Submodule.span ℝ (range D) = ⊤) {r : ℝ} (p : r ≠ 0)
    (h : ∀ i, coordinateWord W (.leaf (a i)) x = r • D i) : BracketRank W x := by
  apply bracketRank_iff.mpr
  change Submodule.span ℝ (range (fun w => coordinateWord W w x)) = ⊤
  apply top_unique
  rw [← d]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have j : r • D i ∈ Submodule.span ℝ (range (fun w => coordinateWord W w x)) :=
    Submodule.subset_span ⟨_,h i⟩
  have m := Submodule.smul_mem _ r⁻¹ j
  rw [inv_smul_smul₀ p] at m
  exact m

theorem cutoff_bracket_bound {U : Set E} (k : IsCompact K)
    (a : ι → α) (b : β → α) (j : Function.Injective b) (D : β → E)
    (d : Submodule.span ℝ (range D) = ⊤)
    (r : ∀ x ∈ U, BracketRank V x)
    (g : ∀ x ∈ U, ∀ i, (V i).val =ᶠ[𝓝 x] (W (a i)).val)
    (z : E → ℝ) (p : ∀ x ∉ U, z x ≠ 0) (e : ∀ x ∉ K, z x = 1)
    (s : ∀ x i, coordinateWord W (.leaf (b i)) x = z x • D i) :
    ∃ (S : Finset (Word α)) (c : ℝ), 0 < c ∧ ∀ x, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord W w x))^2 := by
  refine exterior_bracket_bound k ?_ b j D d (fun x i t => by rw [s,e x i,one_smul])
  intro x _
  by_cases i : x ∈ U
  · exact (r x i).locality a (g x i)
  exact rank_of_scaled_frame b D d (p x i) (s x)

end
end LiYau.VectorForm
