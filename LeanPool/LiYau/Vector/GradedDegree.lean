/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedEvaluation

/-! # Structure coefficients preserve homogeneous degree -/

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

namespace BasisWords
variable (b : BasisWords V w)
include b


omit [Fintype ι] in
theorem scale_coeff (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (u : Word ι) (a : ℝ) (p : 0 < a) :
    anisotropic (degrees w) a p (b.coeff u) = a^u.length • b.coeff u := by
  apply b.injective
  ext1 z
  obtain ⟨y,rfl⟩ := (anisotropic σ a p).surjective z
  rw [← field_scale d,map_smul,Pi.smul_apply,b.recover,order d u a p]

omit [Fintype ι] in
theorem support (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (u : Word ι) (i : β) (h : degrees w i ≠ u.length) : b.coeff u i = 0 := by
  have g := congrFun (b.scale_coeff d u 2 (by norm_num)) i
  rw [anisotropic_apply,Pi.smul_apply,smul_eq_mul] at g
  by_contra q
  exact h ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_right_cancel₀ q g))

/-- The bilinear bracket expression in the chosen word basis. -/
def twist (b : BasisWords V w) (x y : P) : P :=
  ∑ i, ∑ k, (x i * y k) • b.coeff (.bracket (w k) (w i))

omit [Fintype ι] in
theorem twist_smooth : ContDiff ℝ ∞ (fun z : P × P => b.twist z.1 z.2) := by
  unfold twist
  fun_prop

omit [Fintype ι] in
theorem twist_triangular (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (x : P) : Triangular (degrees w) (b.twist x) := by
  intro i y z h
  simp only [twist,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases q : degrees w l < degrees w i
  · rw [h l q]
  have e : degrees w i ≠ (Word.bracket (w l) (w k)).length := by
    rw [Word.length]
    have := length_pos (w k)
    unfold degrees at *
    omega
  rw [b.support d _ _ e,smul_zero,smul_zero]

end BasisWords

end Graded

end
end LiYau.VectorForm
