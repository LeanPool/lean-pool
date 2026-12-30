/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Helpers for `offerDecomposition`: clocks, `EReal` sums and `ℝ≥0∞` bounds

Source: Part V, Section 9.3. General lemmas used by the assembly of the offer decomposition:
* a window lemma for two parametrized walks that agree up to an occurrence shift on a nominal
window;
* sums of finite `EReal` values;
* `ℝ≥0∞` bounds for the absolute value of a sum of reals each bounded by one majorant.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferDecompositionAux

/-- If `p` and `q` agree on the nominal window `[e - 2, e + 2]` of `p` after the shift `sh`, and the
clock of `q` at
`v` is within `3/2` of `e`, then the clock of `p` at `v - sh` is in the window. -/
theorem clock_window (p q : ParametrizedWalk) (sh e v : ℝ)
    (hag : ∀ u : ℝ, e - 2 ≤ p.val.2 u → p.val.2 u ≤ e + 2 → q.val.2 (u + sh) = p.val.2 u)
    (h1 : e - 3 / 2 ≤ q.val.2 v) (h2 : q.val.2 v ≤ e + 3 / 2) :
    e - 2 ≤ p.val.2 (v - sh) ∧ p.val.2 (v - sh) ≤ e + 2 := by
  constructor
  · by_contra hlt
    have hlt := not_le.1 hlt
    have hle : v - sh < cutParameter p (e - 2) := by
      refine not_le.1 fun hh => ?_
      rw [Roads.cutParameter_le_iff] at hh
      exact absurd hh (not_le.2 hlt)
    have hc := Roads.clock_cutParameter p (e - 2)
    have h3 := hag (cutParameter p (e - 2)) (by rw [hc]) (by rw [hc]; linarith)
    rw [hc] at h3
    have hm := q.property.2.1 (show v ≤ cutParameter p (e - 2) + sh by linarith)
    linarith
  · by_contra hlt
    have hlt := not_le.1 hlt
    have hle : cutParameter p (e + 2) ≤ v - sh := by
      rw [Roads.cutParameter_le_iff]; exact hlt.le
    have hc := Roads.clock_cutParameter p (e + 2)
    have h3 := hag (cutParameter p (e + 2)) (by rw [hc]; linarith) (by rw [hc])
    rw [hc] at h3
    have hm := q.property.2.1 (show cutParameter p (e + 2) + sh ≤ v by linarith)
    linarith

/-- A finite sum of `EReal` values with no infinite term is the cast of the sum of the real values.
-/
theorem sum_eq_coe_sum_toReal {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (h : ∀ i ∈ s, a i ≠ ⊤ ∧ a i ≠ ⊥) :
    ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), EReal.coe_add,
      EReal.coe_toReal (h i (Finset.mem_insert_self _ _)).1 (h i (Finset.mem_insert_self _ _)).2]

/-- The absolute value of a sum of two reals, bounded in `ℝ≥0∞`. -/
theorem ofReal_abs_add_le (a b : ℝ) :
    ENNReal.ofReal |a + b| ≤ ENNReal.ofReal |a| + ENNReal.ofReal |b| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le a b)

/-- The absolute value of a finite sum of reals each bounded by `U`. -/
theorem ofReal_abs_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (U : ℝ≥0∞)
    (h : ∀ i ∈ s, ENNReal.ofReal |a i| ≤ U) :
    ENNReal.ofReal |∑ i ∈ s, a i| ≤ (s.card : ℝ≥0∞) * U := by
  calc ENNReal.ofReal |∑ i ∈ s, a i| ≤ ENNReal.ofReal (∑ i ∈ s, |a i|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ s, ENNReal.ofReal |a i| := ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)
    _ ≤ ∑ i ∈ s, U := Finset.sum_le_sum h
    _ = s.card * U := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The absolute value of a sum of four reals, bounded in `ℝ≥0∞`. -/
theorem ofReal_abs_add4 (a b c d : ℝ) :
    ENNReal.ofReal |a + b + c + d| ≤
      ENNReal.ofReal |a| + ENNReal.ofReal |b| + ENNReal.ofReal |c| + ENNReal.ofReal |d| := by
  calc ENNReal.ofReal |a + b + c + d| ≤ ENNReal.ofReal |a + b + c| + ENNReal.ofReal |d| :=
        ofReal_abs_add_le _ _
    _ ≤ (ENNReal.ofReal |a + b| + ENNReal.ofReal |c|) + ENNReal.ofReal |d| := by
        gcongr; exact ofReal_abs_add_le _ _
    _ ≤ ((ENNReal.ofReal |a| + ENNReal.ofReal |b|) + ENNReal.ofReal |c|) + ENNReal.ofReal |d| := by
        gcongr; exact ofReal_abs_add_le _ _

/-- The absolute value of a sum of five reals, bounded in `ℝ≥0∞`. -/
theorem ofReal_abs_add5 (a b c d e : ℝ) :
    ENNReal.ofReal |a + b + c + d + e| ≤
      ENNReal.ofReal |a| + ENNReal.ofReal |b| + ENNReal.ofReal |c| + ENNReal.ofReal |d| +
        ENNReal.ofReal |e| := by
  calc ENNReal.ofReal |a + b + c + d + e| ≤ ENNReal.ofReal |a + b + c + d| + ENNReal.ofReal |e| :=
        ofReal_abs_add_le _ _
    _ ≤ _ := by gcongr; exact ofReal_abs_add4 _ _ _ _

end AhlbergHoffman.Strict.Improvement.OfferDecompositionAux
