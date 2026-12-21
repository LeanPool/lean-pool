/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzqHorizonDensity

/-! Supports the binary-movie formalization, beginning with `jetGenerator`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Combined no-jump and jump generator on state-indexed quadratic coefficients. -/
def jetGenerator : Mat (JetSite X) := stillGen C+∑ j,jumpJet C j
/-- Embed a state observable as the constant coefficient of a quadratic. -/
def baseJet (f : X → ℝ) (x : JetSite X) := if x.2=0 then f x.1 else 0
/-- Apply the continuous-time generator by summing rate-weighted differences of observable
values. -/
def physicalAct (f : X → ℝ) (i : X) := (∑ j,C.rate i j*f j)-exits C i*f i
/-- Rate-weighted sum of squared edge scores leaving a state. -/
def localEnergy (i : X) := ∑ j,C.rate i j*(currentScore C i j)^2
theorem jet_action (v : JetSite X → ℝ) (i : X) (k : Fin 3) :
    testM (jetGenerator C) v ⟨i,k⟩=
    testM (stillBlock C i) (fun j => v ⟨i,j⟩) k+
    ∑ j,C.rate i j*testM (shiftJet (currentScore C i j)) (fun l => v ⟨j,l⟩) k := by
  have add (M N : Mat (JetSite X)) (x : JetSite X) :
      testM (M+N) v x=testM M v x+testM N v x := by simp [testM,add_mul,Finset.sum_add_distrib]
  have sumJ (x : JetSite X) : testM (∑ j,jumpJet C j) v x=∑ j,testM (jumpJet C j) v x := by
    simp only [testM,Matrix.sum_apply,Finset.sum_mul];rw [Finset.sum_comm]
  rw [jetGenerator,add,sumJ,stillGen,block_action];simp only [jump_action]
theorem jet_on_base (f : X → ℝ) : testM (jetGenerator C) (baseJet f)=baseJet (physicalAct C f) := by
  funext x;rcases x with ⟨i,k⟩
  rw [jet_action];fin_cases k <;>
    simp [testM,stillBlock,baseJet,diffJet,shiftJet,physicalAct,Matrix.one_apply];ring
theorem jet_on_square : testM (jetGenerator C) (terminalJet 2) = baseJet (localEnergy C) := by
  funext x; rcases x with ⟨i, k⟩
  rw [jet_action];
  fin_cases k <;>
    simp [testM, stillBlock, baseJet, diffJet, shiftJet, localEnergy, terminalJet, exitSlope,
      exits, Matrix.one_apply, ← Finset.mul_sum, mul_left_comm];
  ring
omit [DecidableEq X] in
theorem occupation_annihilates (f : X → ℝ) : ∑ i,C.π i*physicalAct C f i=0 := by
  simp only [physicalAct,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  simp only [←mul_assoc,←Finset.sum_mul,←C.stationary,←Finset.mul_sum,exits]
/-- Stationary average of the constant coefficients of a state-indexed polynomial. -/
def ordinaryJet (f : JetSite X → ℝ) := ∑ i,C.π i*f ⟨i,0⟩
omit [DecidableEq X] in
theorem ordinary_base (f : X → ℝ) : ordinaryJet C (baseJet f)=∑ i,C.π i*f i := by
  simp [ordinaryJet,baseJet]
theorem tested_identity (v : JetSite X → ℝ) : testM (1:Mat (JetSite X)) v=v := by
  funext x;simp [testM,Matrix.one_apply,ite_mul]
theorem powered_base (n : ℕ) (f : X → ℝ) :
    testM ((jetGenerator C)^n) (baseJet f)=baseJet ((physicalAct C)^[n] f) := by
  induction n with
  | zero => simp [tested_identity]
  | succ n ih =>
    rw [pow_succ'];simp only [funext (test_mul (jetGenerator C) ((jetGenerator C)^n) (baseJet f)),
        ih,jet_on_base,Function.iterate_succ_apply']
theorem base_powers_vanish (n : ℕ) (f : X → ℝ) :
    ordinaryJet C (testM ((jetGenerator C)^(n+1)) (baseJet f))=0 := by
  rw [powered_base,ordinary_base,Function.iterate_succ_apply',occupation_annihilates]
end A62U12.Ideal
