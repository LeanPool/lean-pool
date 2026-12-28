/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Reference

/-! # A lower bound even when a global phase is irrelevant -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Parallel complex spin columns, tested by their alternating product.
We use this predicate only with an explicit nonvanishing condition. -/
def parallelSpin (v u : UniformCell2) : Prop := wedge v u = 0

theorem parallel_scale (v : UniformCell2) (c : ℂ) : parallelSpin (c • v) v := by
  simp only [parallelSpin, wedge, Pi.smul_apply, smul_eq_mul]
  ring

theorem parallel_common {v u w : UniformCell2} (hw : w ≠ 0)
    (hv : parallelSpin w v) (hu : parallelSpin w u) : parallelSpin v u := by
  unfold parallelSpin wedge at hv hu ⊢
  by_cases a : w 0 = 0
  · have b : w 1 ≠ 0 := by
      intro e
      apply hw
      funext i
      fin_cases i
      · exact a
      · exact e
    apply mul_left_cancel₀ b
    linear_combination v 1 * hu - u 1 * hv
  apply mul_left_cancel₀ a
  linear_combination v 0 * hu - u 0 * hv

/-- A receiver column for which the four possible inputs lie on
different complex lines. It need not be a unit vector. -/
def witness : UniformCell2 := ![1, 2]

theorem witness_ne : witness ≠ 0 := by
  intro e
  have h := congrFun e 0
  simp [witness] at h

theorem distinct_lines (a b : Fin 4)
    (h : parallelSpin (decode a witness) (decode b witness)) : a = b := by
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    norm_num [parallelSpin, wedge, decode, (turns _).1, (turns _).2.1, (turns _).2.2.1,
      (turns _).2.2.2, witness, Complex.ext_iff] at h

theorem witness_inputs {z : ℂ} (hz : balanced z) (a : Fin 4) :
    decode a witness ≠ 0 := by
  intro e
  have h := encode_decode hz a witness
  rw [e] at h
  apply witness_ne
  rw [← h]
  funext i
  simp [branch_at]

/-- A decoder that is asked only for a nonzero representative of the input
line. Its output may depend arbitrarily on the received column and message. -/
def restoresLine {M : Type} (z : ℂ) (send : Fin 4 → M)
    (D : M → UniformCell2 → UniformCell2) : Prop :=
  ∀ a v, v ≠ 0 →
    let u := D (send a) (branch z z v a)
    u ≠ 0 ∧ parallelSpin u v

theorem message_lines {z : ℂ} (hz : balanced z) {M : Type}
    (send : Fin 4 → M) (D : M → UniformCell2 → UniformCell2)
    (h : restoresLine z send D) : Function.Injective send := by
  have test (a : Fin 4) :
      D (send a) witness ≠ 0 ∧ parallelSpin (D (send a) witness) (decode a witness) := by
    simpa only [encode_decode hz] using h a _ (witness_inputs hz a)
  intro a b e
  have ha := test a
  rw [e] at ha
  exact distinct_lines a b (parallel_common ha.1 ha.2 (test b).2)

theorem line_capacity {z : ℂ} (hz : balanced z) {M : Type} [Fintype M]
    (send : Fin 4 → M) (D : M → UniformCell2 → UniformCell2)
    (h : restoresLine z send D) :
    4 ≤ Fintype.card M := by
  simpa using Fintype.card_le_of_injective send (message_lines hz send D h)

theorem one_bit_impossible {z : ℂ} (hz : balanced z) (send : Fin 4 → Bool)
    (D : Bool → UniformCell2 → UniformCell2) : ¬ restoresLine z send D := by
  intro h
  have bad := line_capacity hz send D h
  norm_num at bad

theorem two_bits_suffice {z : ℂ} (hz : balanced z) :
    restoresLine z bits (fun b => decode (label b)) := by
  intro a v hv
  simp only [two_bits hz]
  exact ⟨hv, by unfold parallelSpin wedge; ring⟩

end C19Teleportation
