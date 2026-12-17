/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Branch
public import LeanPool.OrdinaryChowla.StepDrop.Close
public import LeanPool.OrdinaryChowla.StepDrop.Zero

/-! # Fixed-degree induction

All cost bounds are uniform in the dimension. Each invocation consumes
one filtration level. It never iterates according to the dimension of
a subgroup. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

attribute [local instance] Branch.ring Branch.alg Branch.topology Branch.add Branch.smul
  Branch.hausdorff

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Branch.close {b C : ℕ} (hb : 2 ≤ b) (ih : Criterion.{u} s b)
    (hm : ProductLaw.{u} (s + 1) C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {T : D.Niltest wt} {H p : ℝ}
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) (hH : Real.exp ((p + b) ^ b) ≤ H)
    (B : Branch D T H p) : Conclusion D T H (closeCost C ((p + b) ^ b)) := by
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hg := growth hb hp'
  have hrec := ih B.Q B.w B.adapted B.S B.a B.q B.n p H hp B.complexity hH
    B.shift B.pos B.stride B.lower B.upper B.bias
  exact close_diagram D B.E B.Q hm w hw (hp'.trans hg) hH'
    (hD.mono D hg) (B.cost.mono B.E hg) (B.complexity.1.mono B.Q hg) B.top B.φ B.filtered
    B.inj (B.embedding.mono B.E D hg) (B.projection.mono B.E B.Q hg) T B.S
    B.left B.right B.obs B.Y B.curve B.X B.Z (B.outer.mono D hH' hg) B.exactness hrec

theorem step_budget (a b C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p →
      ((p + a) ^ a + b) ^ b ≤ (p + A) ^ A ∧ closeCost C (((p + a) ^ a + b) ^ b) ≤ (p + A) ^ A := by
  obtain ⟨D, hD, hclose⟩ := close_budget C
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C a) ^ a + Polynomial.C b) ^ b
  obtain ⟨A, hA, h⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C D) ^ D)
  refine ⟨A, hA, ?_⟩
  intro p hp
  let r := ((p + a) ^ a + b) ^ b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcost : (r + D) ^ D ≤ (p + A) ^ A := by
    simpa [r, P, Polynomial.eval₂_pow] using h p hp
  exact ⟨(growth hD hr).trans hcost, (hclose r hr).trans hcost⟩

theorem step {a b : ℕ} (ha : 2 ≤ a) (hstep : Single.{u} s a)
    (hb : 2 ≤ b) (ih : Criterion.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} (s + 1) C := by
  obtain ⟨C, _, hm⟩ := product_law.{u} (s + 1)
  obtain ⟨A, hA, hcost⟩ := step_budget a b C
  apply of_centered hA
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hg := growth ha hp'
  obtain ⟨h₂, h₃⟩ := hcost p hp'
  have hH₂ := (Real.exp_le_exp.mpr h₂).trans hH
  have hH₁ := (Real.exp_le_exp.mpr (growth hb (hp'.trans hg))).trans hH₂
  obtain ⟨U, hU, ⟨B⟩⟩ := hstep D w hw T n p H hp hT hH₁ hn hn' hB
  have hU' := B.close D hb ih hm w hw (hp.trans hg) (hT.1.mono D hg) hH₂
  exact (hU.transfer D hU').mono D ((Real.exp_pos _).trans_le hH) h₃

theorem criterion_of_single
    (h : ∀ n, ∃ C : ℕ, 2 ≤ C ∧ Single.{u} n C) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  induction s with
  | zero => exact ⟨2, le_rfl, zero⟩
  | succ n ih =>
    obtain ⟨a, ha, hs⟩ := h n
    obtain ⟨b, hb, hi⟩ := ih
    exact step ha hs hb hi

end Chowla.StepDrop
