/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzdForwardTape
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzeContinuation

/-! Supports the binary-movie formalization, beginning with `stateValue`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete register measurable structure for propagation of the tape law. -/
local instance spacePropagate (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesPropagate (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
/-- Length-biased expected tape value at a prescribed fraction of the initial interval. -/
def stateValue (k c hc b n) (θ : Fraction) (P : Tape (Reg k) → ℝ≥0∞) :=
  expectation k c hc b n (fun x v => (v 0:ℝ≥0∞)*P (attachReg b x v (residualTime (v 0) θ)))
theorem state_test_meas {k n} (b) (x : Buffers k n) (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P) :
    Measurable (fun p : Block n×Fraction => P (attachReg b x p.1 (residualTime (p.1 0) p.2))) := by
  exact mP.comp ((attach_meas b x).comp (measurable_fst.prodMk (show Measurable (fun p :
    Block n×Fraction => residualTime (p.1 0) p.2) by unfold residualTime;fun_prop)))
theorem propagate (k c hc b n) (θ : Fraction) (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P) :
    stateValue k c hc b (n + 1) θ P = stateValue k c hc b n θ (nextValue k c hc P) := by
  have meas (x : Buffers k (n + 1)) :
    Measurable
      (fun v : Block (n + 1) => (v 0 : ℝ≥0∞) * P (attachReg b x v (residualTime (v 0) θ))) :=
    (by fun_prop : Measurable (fun v : Block (n + 1) => (v 0 : ℝ≥0∞))).mul
      ((state_test_meas b x P mP).comp measurable_prodMk_right)
  unfold stateValue; rw [expectation_succ _ _ _ _ _ _ meas]
  congr 1; funext x v
  let h := attachReg b x v (residualTime (v 0) θ)
  have eq : (!h.2.1.1) = on b (n + 1 : ℕ) := (congrArg Prod.fst (slot_succ b n)).symm
  rw [show nextValue k c hc P (attachReg b x v (residualTime (v 0) θ)) = nextValue k c hc P h
      from rfl,
    next_disintegrated _ _ _ _ mP h, eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  have z (s : ℝ≥0) : (Fin.snoc (α := fun _ => ℝ≥0) v s) 0 = v 0 := by rw [Fin.snoc_apply_zero]
  simp only [z, attach_snoc, lintegral_const_mul' _ _ (ENNReal.coe_ne_top : (v 0 : ℝ≥0∞) ≠ ⊤)]
  exact mul_left_comm _ _ _
theorem run_prefix (k c hc b n) (W : ℝ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) (θ :
    Fraction) :
    stateValue k c hc b n θ (trunc k c hc W E 0)=stateValue k c hc b 0 θ (trunc k c hc W E n) := by
  have loop (j m : ℕ) : stateValue k c hc b j θ (trunc k c hc W E m)=
      stateValue k c hc b 0 θ (trunc k c hc W E (m+j)) := by
    induction j generalizing m with
    | zero => simp
    | succ j ih =>
      rw [propagate _ _ _ _ _ _ _ (trunc_meas _ _ _ _ mE m),←funext
        (through_cap k c hc W E m),ih,show m+1+j=m+(j+1) by omega]
  simpa using loop n 0
end A62U12.Ideal
