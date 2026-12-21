/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Triangle
import Mathlib.Probability.ConditionalProbability

/-!
# Adjacent-row inequalities

In BFPS (3.10) and (3.12), the parent is at most the child on its right.
Interlacing additionally requires the child on its left to be strictly smaller.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The weak comparison with the child on the right. -/
def arrayRelaxed {N : ℕ} (A : ParticleArray N) : Prop :=
  ∀ (n : Fin N) (hn : n.val + 1 < N) (i : Fin (n.val + 1)),
    A n i ≤ A ⟨n.val + 1, hn⟩ i.succ

open Classical in
/-- The two adjacent comparisons for interlacing. -/
def arrayInterlaces {N : ℕ} (A : ParticleArray N) : Prop :=
  arrayRelaxed A ∧ ∀ (n : Fin N) (hn : n.val + 1 < N) (i : Fin (n.val + 1)),
    A ⟨n.val + 1, hn⟩ i.castSucc < A n i

open Classical in
theorem strictMono_arrayRow {N : ℕ} (A : ParticleArray N) (hA : arrayInterlaces A)
    (n : Fin N) : StrictMono (A n) := by
  obtain ⟨k, hk⟩ := n
  cases k with
  | zero =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact Fin.elim0 i
  | succ k =>
    exact Fin.strictMono_iff_lt_succ.mpr fun i =>
      (hA.2 ⟨k, by omega⟩ hk i).trans_le (hA.1 ⟨k, by omega⟩ hk i)

open Classical in
theorem strictMono_arrayTop {N : ℕ} (A : ParticleArray N) (hA : arrayInterlaces A) :
    StrictMono (arrayTop A) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N =>
    intro i j hij
    exact strictMono_arrayRow A hA (Fin.last N) hij

open Classical in
theorem strictAnti_arrayEdge {N : ℕ} (A : ParticleArray N) (hA : arrayInterlaces A) :
    StrictAnti (arrayEdge A) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N =>
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact hA.2 i.castSucc i.succ.isLt 0

end KPZDirectedLandscape.TASEP
