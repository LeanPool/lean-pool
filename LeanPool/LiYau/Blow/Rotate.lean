/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Atlas

/-! # Converting a rotated normalized frame into a uniformly controlled frame -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}

open NormedSpace
omit [LieGroup I ∞ X] [Fintype ι] [I.Boundaryless]

theorem rotated_operator (v : E) (p : r ≠ 0) (c : ‖A - 1‖ < 1 / 8)
    (a : ∀ v, Rotation.Derivation L (R v))
    (d : 1 ≤ D) (b : ∀ v, ‖W.rescale (exp (R v)) 0 r‖ ≤ D)
    : ∃ B, Good (2*D) B ∧ exp (R v) * (scale W r * A) = scale W r * B := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  let Z := fun w => W.rescale (exp (R w)) 0 r
  have e (w) : exp (R w) * scale W r = scale W r * Z w := by
    refine scale_preserve W (fun n => ?_) p
    simpa only [one_smul] using (tower_preserved (a w) n).flow 1
  have i (w) : Z (-v) (Z v w) = w := by
    have q : scale W r * (Z (-v)*Z v) = scale W r := by
      rw [← mul_assoc,← e,mul_assoc,← e,← mul_assoc,map_neg,
        ← exp_add_of_commute (Commute.neg_left (Commute.refl (R v))),neg_add_cancel,
        NormedSpace.exp_zero,one_mul]
    have m : scale W r (Z (-v) (Z v w)) = scale W r w := DFunLike.congr_fun q w
    exact Function.LeftInverse.injective (show Function.LeftInverse (scale W r⁻¹) (scale W r)
      from cancel' W p) m
  rw [← mul_assoc,e,mul_assoc]
  refine ⟨_,fun w => ?_,rfl⟩
  have l (y z : E) : ‖Z y z‖ ≤ D * ‖z‖ :=
    ((Z y).le_opNorm z).trans (mul_le_mul_of_nonneg_right (b y) (norm_nonneg _))
  have g := l (-v) (Z v (A w))
  rw [i] at g
  obtain ⟨m,n⟩ := Large.almost_id c w
  change ‖w‖ ≤ 2*D*‖Z v (A w)‖ ∧ ‖Z v (A w)‖ ≤ 2*D*‖w‖
  exact ⟨by linarith,by nlinarith [l v (A w)]⟩

theorem rotated {v : E} (p : r ≠ 0) (c : ‖A - 1‖ < 1 / 8)
    (a : ∀ v, Rotation.Derivation L (R v))
    (d : 1 ≤ D) (b : ∀ v, ‖W.rescale (exp (R v)) 0 r‖ ≤ D)
    (h : Body I P u (exp (R v) * (scale W r * A))) :
    ∃ B, Good (2*D) B ∧ Body I P u (scale W r * B) := by
  obtain ⟨B,hB,e⟩ := rotated_operator W v p c a d b
  rw [e] at h
  exact ⟨B,hB,h⟩

end Blow
end
end LiYau.Horizontal
