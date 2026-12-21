/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzcPrefixIntegration

/-! Supports the binary-movie formalization, beginning with `story`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Construct the alternating Boolean tape from an initial residual time and successive
durations. -/
def story (b : Bool) : (n : ℕ)→Block n→ℝ→Tape Bool
  | 0, _, s => (s,b,fun _ => b)
  | n+1, v, s => advance id (story b n (Fin.init v) s,(on b (n+1:ℕ),v (Fin.last (n+1))))
theorem story_meas (b n) : Measurable (fun p : Block n×ℝ => story b n p.1 p.2) := by
  induction n with
  | zero => exact measurable_snd.prodMk measurable_const
  | succ n ih =>
    exact (advance_meas id measurable_id).comp ((ih.comp ((Measurable.of_eval (fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_fst)).prodMk measurable_snd)).prodMk
      (measurable_const.prodMk ((measurable_pi_apply _).comp measurable_fst)))
theorem first_init (n : ℕ) (v : Lengths) : Fin.init (first (n+1) v)=first n v := rfl
theorem story_clock (b n) (v : Lengths) (a : ℝ) :
    (story b n (first n v) ((v 0:ℝ)-a)).1=edge v (n+1:ℕ)-a := by
  induction n with
  | zero => change _=edge v (0+1)-_;rw [edge_next,edge_zero,zero_add];rfl
  | succ n ih =>
    change (story b n (Fin.init (first (n+1) v)) _).1+_=_
    rw [first_init,ih,show ((n+1+1:ℕ):ℤ)=((n+1:ℕ):ℤ)+1 by omega,edge_next]
    change _+(v (n+1:ℕ):ℝ)=_;ring
theorem story_paints (b n) {v : Lengths} (hv : good v) (a : ℝ) (ha : 0 ≤ a) (t : ℝ)
    (ht : 0 ≤ t) (he : a + t < edge v (n + 1 : ℕ)) :
    (story b n (first n v) ((v 0 : ℝ) - a)).2.2 t = paintAt true b (v, a) t := by
  induction n with
  | zero =>
    change b = _
    rw [paint_owns hv b a t (n := 0) (by rw [edge_zero]; linarith) he]
    cases b <;> decide
  | succ n
    ih =>
    change
      (if (story b n (Fin.init (first (n + 1) v)) _).1 ≤ t then on b (n + 1 : ℕ) else _) = _
    rw [first_init, story_clock]; split
    · next h => exact (paint_owns hv b a t (n := (n + 1 : ℕ)) (by linarith) he).symm
    · next h => exact ih (by linarith)
/-- Attach the terminal register to the Boolean history built from a duration block. -/
def attachReg {k n : ℕ} (b : Bool) (x : Buffers k n) (v : Block n) (s : ℝ) : Tape (Reg k) :=
  let h := story b n v s
  (h.1,lastReg b x,h.2.2)
/-- Discrete register measurable structure for the forward tape calculation. -/
local instance spaceForwardTape (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesForwardTape (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem attach_meas {k n} (b) (x : Buffers k n) : Measurable (fun p :
    Block n×ℝ => attachReg b x p.1 p.2) :=
  (measurable_fst.comp (story_meas b n)).prodMk (measurable_const.prodMk
    ((measurable_snd.comp measurable_snd).comp (story_meas b n)))
theorem attach_snoc {k n} (b) (x : Buffers k n) (y : Buffer k) (v : Block n) (t : ℝ≥0) (s : ℝ) :
    attachReg b (Fin.snoc x y) (Fin.snoc v t) s=
      advance Prod.fst (attachReg b x v s,((on b (n+1:ℕ),y),t)) := by
  simp [attachReg,story,advance,lastReg]
end A62U12.Ideal
