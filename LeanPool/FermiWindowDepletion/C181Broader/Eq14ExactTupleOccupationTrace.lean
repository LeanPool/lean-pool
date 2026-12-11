/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ExactTupleBasisIndex
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CartesianHardCompressionCore
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Eq14 Exact Tuple Occupation Trace -/

public section
noncomputable section
open scoped BigOperators

namespace C181Broader

/-- The exact n+1 tuple occupation list is summable, keeps the first-factor
defect floor, and has trace equal to the corresponding power of the same
one-body trace. This uses the full index set Fin(n+1) → I, not a value set. -/
theorem eq14_tuple_occupation_trace_gap {I : Type*} (ell : I → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hn : ∀ i, 0 ≤ ell i) (hg : ∀ i, δ ≤ 1 - ell i) (hs : Summable ell)
    (n : ℕ) :
    let m (p : Fin (n + 1) → I) : ℝ := ∏ j, ell (p j)
    Summable m ∧ (∀ p, 0 ≤ m p) ∧ (∀ p, δ ≤ 1 - m p) ∧
      (∑' p, m p) = (∑' i, ell i)^(n + 1) := by
  induction n with
  | zero =>
    let e := Equiv.funUnique (Fin 1) I
    let m (p : Fin 1 → I) : ℝ := ∏ j, ell (p j)
    have he (p : Fin 1 → I) : m p = ell (e p) := eq14_tuple_occupation_one ell p
    have hSum : Summable (fun p : Fin 1 → I => ell (e p)) := (e.summable_iff).2 hs
    refine ⟨hSum.congr (fun p => (he p).symm), fun p => ?_, fun p => ?_, ?_⟩
    · change 0 ≤ m p
      rw [he p]
      exact hn (e p)
    · change δ ≤ 1 - m p
      rw [he p]
      exact hg (e p)
    · change (∑' p, m p) = (∑' i, ell i)^1
      rw [pow_one]
      exact (tsum_congr he).trans (e.tsum_eq ell)
  | succ n ih =>
    let m (p : Fin (n + 1) → I) : ℝ := ∏ j, ell (p j)
    let q (p : Fin (n + 1 + 1) → I) : ℝ := ∏ j, ell (p j)
    let e := Fin.succFunEquiv I (n + 1)
    obtain ⟨hm, hm0, hmg, hTrace⟩ := ih
    have h1 (i : I) : ell i ≤ 1 := sub_nonneg.mp (hδ.le.trans (hg i))
    let w (p : (Fin (n + 1) → I) × I) : ℝ := m p.1 * ell p.2
    have he (p : Fin (n + 1 + 1) → I) : w (e p) = q p := eq14_tuple_occupation_succ ell (n + 1) p
    obtain ⟨hw, hw0, hwg⟩ := eq14_cartesian_occupation_gap m ell hm0 hn h1 hmg hm hs
    have hSum : Summable (fun p : Fin (n + 1 + 1) → I => w (e p)) := (e.summable_iff).2 hw
    refine ⟨hSum.congr he, fun p => ?_, fun p => ?_, ?_⟩
    · change 0 ≤ q p
      rw [← he p]
      exact hw0 (e p)
    · change δ ≤ 1 - q p
      rw [← he p]
      exact hwg (e p)
    · change (∑' p, q p) = (∑' i, ell i)^(n + 1 + 1)
      calc
        _ = ∑' p, w (e p) := tsum_congr (fun p => (he p).symm)
        _ = ∑' p, w p := e.tsum_eq w
        _ = (∑' p, m p) * ∑' i, ell i := (hm.tsum_mul_tsum hs hw).symm
        _ = _ := by
          rw [hTrace]
          exact (pow_succ _ _).symm

end C181Broader
