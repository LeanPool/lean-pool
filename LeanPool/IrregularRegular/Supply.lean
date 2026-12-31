/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Events
public import LeanPool.IrregularRegular.Tail
import Mathlib.Tactic

/-! The fixed-type concentration part of Lemma 5.2. The separate edge-atom
estimate (Lemma 3.4) is not assumed here: the bound is in terms of the actual
sum of the candidate event probabilities. -/

public section

open Finset MeasureTheory
open scoped BigOperators Sym2

namespace IrregularRegular

/-- Choose endpoints for an unordered pair; all bounds are valid for either ordering. -/
noncomputable def endpoints {V : Type*} (e : Sym2 V) : V × V :=
  Classical.choose (show ∃ p : V × V, s(p.1, p.2) = e from by
    induction e using Sym2.ind with
    | mk x y => exact ⟨(x, y), rfl⟩)

theorem endpoints_mk {V : Type*} (e : Sym2 V) : s((endpoints e).1, (endpoints e).2) = e :=
  Classical.choose_spec (show ∃ p : V × V, s(p.1, p.2) = e from by
    induction e using Sym2.ind with
    | mk x y => exact ⟨(x, y), rfl⟩)

/-- Candidate event on each unordered edge. -/
@[expose] noncomputable def edgeCandidateEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) (p : Bool) (e : Sym2 V) : Set (V → ℝ) :=
  candidateEvent G (endpoints e).1 (endpoints e).2 a b p

/-- Fixed-type lower-tail bound in terms of its positive mean `m`.
This bound does not assert positivity of `m` or any lower bound on it. -/
theorem candidate_lower_tail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hG : G.IsRegularOfDegree d)
    (a b : ℕ) (p : Bool)
    (m : ℝ) (hm : m = ∑ e ∈ G.edgeFinset, (labelMeasure V).real (edgeCandidateEvent G a b p e))
    (hmpos : 0 < m) :
    (labelMeasure V) {x | (∑ e ∈ G.edgeFinset,
      (edgeCandidateEvent G a b p e).indicator (1 : (V → ℝ) → ℝ) x) < m / 2} ≤
      ENNReal.ofReal (4 * ((2 * d * (d + 1) ^ 2 : ℕ) : ℝ) / m) := by
  classical
  rw [hm]
  refine lower_tail_count_le (labelMeasure V) G.edgeFinset (edgeCandidateEvent G a b p)
    (fun e => measurableSet_candidateEvent G (endpoints e).1 (endpoints e).2 a b p)
    (fun e => dependentEdges G (endpoints e).1 (endpoints e).2) _ ?_ ?_ (hm ▸ hmpos)
  · intro e _
    exact card_dependentEdges_le G hG _ _
  · intro e _ f hf hnot
    have hadj : G.Adj (endpoints f).1 (endpoints f).2 := by
      have h := SimpleGraph.mem_edgeFinset.mp hf
      rw [← endpoints_mk f] at h
      simpa only [SimpleGraph.mem_edgeSet] using h
    apply candidate_indep_of_disjoint
    by_contra h
    exact hnot (endpoints_mk f ▸ mem_dependentEdges_of_overlap G _ _ _ _ hadj h)

end IrregularRegular
