/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Padding

/-! # Comparison for arbitrary smooth drift by vertical extension -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (A i))

variable [Fintype ι]

theorem Compare.descend {D : Set E} {C : ℝ} (m : x ∈ D) (g : Compare (drift V h)
    (euclideanCorrection (drift V h)) (x, 0) (D ×ˢ univ) C) : Compare V A x D C := by
  let W := pad (β:=Unit) V
  let B : ι ⊕ Unit → E → ℝ := Sum.elim A (fun _ => 0)
  have f (i) (z : E × ℝ) (_ : z ∈ univ) :
      euclideanCorrection (drift V h) i z = 1 * B i z.1 := by
    rw [one_mul]
    rcases i with i|⟨⟩
    · exact drift_correction h V z i
    exact drift_extra h V z
  intro w c n s hs
  have a : Caloric W B w (Icc (-1) 0 ×ˢ D) :=
    ((pad_agrees V).caloric isOpen_univ (fun _ _ _ => rfl) (fun _ _ => mem_univ _) w).mpr c
  have d := drift_zoom h V
  have e : ∀ q ∈ Icc (-1:ℝ) 0 ×ˢ (D ×ˢ (univ : Set ℝ)),
      (1^2*q.1,q.2.1) ∈ Icc (-1) 0 ×ˢ D := fun q hq => ⟨by simpa using hq.1,hq.2.1⟩
  have j := d.caloric f (fun _ _ => mem_univ _) a e
  have z := g _ j (fun q hq => n _ (e q hq)) s hs
  simp only [one_pow,one_mul,Function.comp_apply] at z
  have H (i) : VectorForm.horizontal (drift V h i) (w s ∘ Prod.fst) (x,0) =
      VectorForm.horizontal (W i) (w s) x := by
    have r : (s,x) ∈ Icc (-1:ℝ) 0 ×ˢ D := ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,m⟩
    simpa using d.first (x:=(x,0)) i (mem_univ _) (f:=w s) (a.joint r).space
  simp only [H] at z
  unfold W at z
  rwa [(pad_agrees (β:=Unit) V).first (mem_univ x)] at z
end
end LiYau.Varying
