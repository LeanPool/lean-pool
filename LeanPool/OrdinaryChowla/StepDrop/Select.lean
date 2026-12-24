/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Sample
public import LeanPool.OrdinaryChowla.StepDrop.Branch
public import LeanPool.OrdinaryChowla.AdaptiveStep.Statement

/-! # Selection of a vertical component without losing the central obstructions -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u
attribute [local instance] Refilter.ring Refilter.alg

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s + 1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Refilter.weaken (B : Refilter D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Refilter D T H r) := by
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr, invariant := B.invariant
    Y := B.Y, X := B.X, Z := B.Z, κ := B.κ, lattice := B.lattice
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

/-- Precise vertical extraction statement used at the top of each stage. -/
def Vertical (C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt) {p : ℝ},
    0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
    Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
    ∃ (U : D.Niltest wt) (η : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE ((p + C) ^ C) ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p + C) ^ C) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
        ∀ x, U.observable (z • x) = c * U.observable x) ∧
      Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x ∈ S, U.eval x‖

theorem select {a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p + C) ^ C) ≤ H →
      Real.exp (-p) * H ≤ n →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      ∃ U : D.Niltest wt, Preserves D T U ∧ U.ComplexityLE ((p + C) ^ C) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 i ∈ Finset.range n, U.eval (fun _ => i)‖ ∧
        Nonempty (Refilter D U H ((p + C) ^ C)) := by
  obtain ⟨C, hC, hcost⟩ := compose a b
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  rw [← box_mean n T.eval] at hB
  obtain ⟨U, η, hU, hc, hη, ht, hpres, hbias⟩ := hvert D T hp' hT (box n) (box_nonempty hn') hB
  have hpr := growth ha hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrC := (growth hb hr).trans hcost'
  have hn0 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  obtain ⟨B⟩ := hfactor D w hw U η n ((p + a) ^ a) H (hp.trans hpr) hc hη ht
    ((Real.exp_le_exp.mpr hcost').trans hH) hn0 hbias
  rw [box_mean] at hbias
  exact ⟨U, ⟨hU, hpres⟩, hc.mono hrC, (Real.exp_le_exp.mpr (neg_le_neg hrC)).trans hbias,
    B.weaken hH' hcost'⟩

end Chowla.StepDrop
