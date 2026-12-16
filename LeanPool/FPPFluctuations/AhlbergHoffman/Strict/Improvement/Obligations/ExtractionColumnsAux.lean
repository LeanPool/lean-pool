/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Helper lemmas for `extraction_columns`

The integer walk of the wall indices starts at `0`, jumps to `v 0`, runs through the pieces and
jumps from `v m` to `jn`.
Its running maximum at the start of piece `i` is `rmax v i = max 0 (v 0) ⊔ ⋯ ⊔ v i`. A piece outside
`Bad` is *good* if it
starts at the running maximum and ends at most at `jn` (all its unit steps are first crossings of
levels in `(0, jn]`),
and *rejected* otherwise. The two scan identities are proved by induction over the pieces, with the
clipped running
maximum `min (rmax v k) (max jn 0)` as the only potential:
* the number of rejected pieces plus that potential is at most the descent so far plus the current
position
  (`inv_cnt`);
* the potential is at most the ascent so far, plus the lengths of the good pieces, plus `q` times
the number of rejected
  pieces (`inv_cover`).
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement.ExtractionColumnsAux

/-- The running maximum of the walk positions `0, v 0, …, v i`. -/
def rmax (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => max 0 (v 0)
  | i + 1 => max (rmax v i) (v (i + 1))

theorem rmax_succ (v : ℕ → ℤ) (i : ℕ) : rmax v (i + 1) = max (rmax v i) (v (i + 1)) := rfl

theorem zero_le_rmax (v : ℕ → ℤ) (i : ℕ) : 0 ≤ rmax v i := by
  induction i with
  | zero => simp [rmax]
  | succ i ih => rw [rmax_succ]; omega

theorem le_rmax (v : ℕ → ℤ) (i : ℕ) : v i ≤ rmax v i := by
  cases i with
  | zero => simp [rmax]
  | succ i => rw [rmax_succ]; omega

theorem rmax_mono (v : ℕ → ℤ) {i j : ℕ} (h : i ≤ j) : rmax v i ≤ rmax v j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [rmax_succ]; omega

/-- A piece outside `Bad` that starts at the running maximum and ends at most at `jn`. -/
def good (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (i : ℕ) : Prop :=
  i ∉ Bad ∧ rmax v i ≤ v i ∧ v (i + 1) ≤ jn

/-- A piece outside `Bad` that is not good (it contains a rejected unit step). -/
def rej (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (i : ℕ) : Prop :=
  i ∉ Bad ∧ ¬ (rmax v i ≤ v i ∧ v (i + 1) ≤ jn)

instance (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) : DecidablePred (good v jn Bad) := fun i => by
  unfold good; infer_instance

instance (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) : DecidablePred (rej v jn Bad) := fun i => by
  unfold rej; infer_instance

/-- The number of rejected pieces among the first `k`. -/
def cnt (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, if rej v jn Bad i then 1 else 0

/-- The descent of the jumps over the pieces of `Bad` among the first `k`. -/
def dsum (v : ℕ → ℤ) (Bad : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, if i ∈ Bad then max (v i - v (i + 1)) 0 else 0

/-- The ascent of the jumps over the pieces of `Bad` among the first `k`. -/
def asum (v : ℕ → ℤ) (Bad : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, if i ∈ Bad then max (v (i + 1) - v i) 0 else 0

/-- The total length of the good pieces among the first `k`. -/
def gsum (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, if good v jn Bad i then v (i + 1) - v i else 0

theorem cnt_succ (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (k : ℕ) :
    cnt v jn Bad (k + 1) = cnt v jn Bad k + if rej v jn Bad k then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem dsum_succ (v : ℕ → ℤ) (Bad : Finset ℕ) (k : ℕ) :
    dsum v Bad (k + 1) = dsum v Bad k + if k ∈ Bad then max (v k - v (k + 1)) 0 else 0 :=
  Finset.sum_range_succ _ _

theorem asum_succ (v : ℕ → ℤ) (Bad : Finset ℕ) (k : ℕ) :
    asum v Bad (k + 1) = asum v Bad k + if k ∈ Bad then max (v (k + 1) - v k) 0 else 0 :=
  Finset.sum_range_succ _ _

theorem gsum_succ (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (k : ℕ) :
    gsum v jn Bad (k + 1) = gsum v jn Bad k + if good v jn Bad k then v (k + 1) - v k else 0 :=
  Finset.sum_range_succ _ _

theorem not_rej_of_mem {v : ℕ → ℤ} {jn : ℤ} {Bad : Finset ℕ} {k : ℕ} (hb : k ∈ Bad) :
    ¬ rej v jn Bad k := fun h => h.1 hb

theorem not_good_of_mem {v : ℕ → ℤ} {jn : ℤ} {Bad : Finset ℕ} {k : ℕ} (hb : k ∈ Bad) :
    ¬ good v jn Bad k := fun h => h.1 hb

/-- Number of rejected pieces: the descent scan. -/
theorem inv_cnt (m q : ℕ) (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ)
    (hv : ∀ i < m, i ∉ Bad → 1 ≤ v (i + 1) - v i ∧ v (i + 1) - v i ≤ (q : ℤ)) :
    ∀ k ≤ m, cnt v jn Bad k ≤
      max (-v 0) 0 + dsum v Bad k + v k - min (rmax v k) (max jn 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [cnt, dsum, Finset.range_zero, Finset.sum_empty, rmax]
    omega
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h1 := le_rmax v k
    have h0 := zero_le_rmax v k
    rw [rmax_succ, cnt_succ, dsum_succ]
    by_cases hb : k ∈ Bad
    · simp only [not_rej_of_mem hb, hb, ↓reduceIte]
      omega
    · obtain ⟨hv1, hv2⟩ := hv k (by omega) hb
      by_cases hg : rmax v k ≤ v k ∧ v (k + 1) ≤ jn
      · have hr : ¬ rej v jn Bad k := fun h => h.2 hg
        simp only [hr, hb, ↓reduceIte]
        omega
      · have hr : rej v jn Bad k := ⟨hb, hg⟩
        simp only [hr, hb, ↓reduceIte]
        omega

/-- Coverage of the levels of `(0, jn]`: the scan of good pieces. -/
theorem inv_cover (m q : ℕ) (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ)
    (hv : ∀ i < m, i ∉ Bad → 1 ≤ v (i + 1) - v i ∧ v (i + 1) - v i ≤ (q : ℤ)) :
    ∀ k ≤ m, min (rmax v k) (max jn 0) ≤
      max (v 0) 0 + gsum v jn Bad k + (q : ℤ) * cnt v jn Bad k + asum v Bad k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [cnt, gsum, asum, Finset.range_zero, Finset.sum_empty, rmax, mul_zero]
    omega
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h1 := le_rmax v k
    have h0 := zero_le_rmax v k
    rw [rmax_succ, cnt_succ, gsum_succ, asum_succ, mul_add]
    by_cases hb : k ∈ Bad
    · simp only [not_rej_of_mem hb, not_good_of_mem hb, hb, ↓reduceIte, mul_zero]
      omega
    · obtain ⟨hv1, hv2⟩ := hv k (by omega) hb
      by_cases hg : rmax v k ≤ v k ∧ v (k + 1) ≤ jn
      · have hr : ¬ rej v jn Bad k := fun h => h.2 hg
        have hgd : good v jn Bad k := ⟨hb, hg⟩
        simp only [hr, hgd, hb, ↓reduceIte, mul_zero]
        have e : rmax v k = v k := le_antisymm hg.1 h1
        omega
      · have hr : rej v jn Bad k := ⟨hb, hg⟩
        have hgd : ¬ good v jn Bad k := fun h => hg h.2
        simp only [hr, hgd, hb, ↓reduceIte, mul_one]
        omega

theorem good_order {v : ℕ → ℤ} {jn : ℤ} {Bad : Finset ℕ} {i i' : ℕ} (hi' : good v jn Bad i')
    (h : i < i') : v (i + 1) ≤ v i' :=
  (le_rmax v (i + 1)).trans ((rmax_mono v (by omega : i + 1 ≤ i')).trans hi'.2.1)

/-- The scan of the integer wall walk (statement of `extraction_columns`). -/
theorem main (m q : ℕ) (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (hBad : Bad ⊆ Finset.range m)
    (hv : ∀ i < m, i ∉ Bad → 1 ≤ v (i + 1) - v i ∧ v (i + 1) - v i ≤ (q : ℤ)) :
    ∃ Crec : Finset ℕ, Crec ⊆ Finset.range m \ Bad ∧
      ((Crec.card : ℤ) ≤ max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i + 1)) 0 + max (v m - jn) 0) ∧
      (∀ i ∈ Finset.range m \ (Bad ∪ Crec), Finset.Ico (v i) (v (i + 1)) ⊆ Finset.Ico 0 jn) ∧
      (∀ i ∈ Finset.range m \ (Bad ∪ Crec), ∀ i' ∈ Finset.range m \ (Bad ∪ Crec), i < i' →
        v (i + 1) ≤ v i') ∧
      (((Finset.Ico 0 jn \ (Finset.range m \ (Bad ∪ Crec)).biUnion
          (fun i => Finset.Ico (v i) (v (i + 1)))).card : ℤ) ≤
        (max (v 0) 0 + ∑ i ∈ Bad, max (v (i + 1) - v i) 0 + max (jn - v m) 0) +
          (q : ℤ) * (max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i + 1)) 0 + max (v m - jn) 0)) := by
  classical
  set Crec : Finset ℕ := (range m).filter (rej v jn Bad) with hCrec
  set G : Finset ℕ := (range m).filter (good v jn Bad) with hG
  have hGeq : range m \ (Bad ∪ Crec) = G := by
    ext i
    simp only [hCrec, hG, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      rej,
      good]
    tauto
  have hcard : (Crec.card : ℤ) = cnt v jn Bad m := by
    simp only [hCrec, cnt, Finset.card_filter]
    push_cast
    rfl
  have hd : dsum v Bad m = ∑ i ∈ Bad, max (v i - v (i + 1)) 0 := by
    simp only [dsum]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hBad]
  have ha : asum v Bad m = ∑ i ∈ Bad, max (v (i + 1) - v i) 0 := by
    simp only [asum]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hBad]
  have hgs : gsum v jn Bad m = ∑ i ∈ G, (v (i + 1) - v i) := by
    simp only [gsum, hG]
    rw [Finset.sum_filter]
  have hA := inv_cnt m q v jn Bad hv m le_rfl
  have hB := inv_cover m q v jn Bad hv m le_rfl
  have hvm := le_rmax v m
  have h0m := zero_le_rmax v m
  rw [hd] at hA
  rw [ha, hgs] at hB
  have hC : (Crec.card : ℤ) ≤ max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i + 1)) 0 + max (v m - jn) 0
    := by
    rw [hcard]
    omega
  refine ⟨Crec, ?_, hC, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hCrec, Finset.mem_filter, Finset.mem_range, rej] at hi
    simp only [Finset.mem_sdiff, Finset.mem_range]
    exact ⟨hi.1, hi.2.1⟩
  · intro i hi
    rw [hGeq] at hi
    simp only [hG, Finset.mem_filter, Finset.mem_range, good] at hi
    intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    have := zero_le_rmax v i
    omega
  · intro i hi i' hi' h
    rw [hGeq] at hi hi'
    simp only [hG, Finset.mem_filter] at hi hi'
    exact good_order hi'.2 h
  · rw [hGeq]
    have hsub : G.biUnion (fun i => Finset.Ico (v i) (v (i + 1))) ⊆ Finset.Ico 0 jn := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ico] at hx ⊢
      obtain ⟨i, hi, hx1, hx2⟩ := hx
      simp only [hG, Finset.mem_filter, good] at hi
      have := zero_le_rmax v i
      omega
    have hdisj : (G : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico (v i) (v (i + 1))) := by
      intro i hi i' hi' hne
      simp only [Finset.mem_coe, hG, Finset.mem_filter] at hi hi'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Ico] at hx hx'
      rcases lt_or_gt_of_ne hne with h | h
      · have := good_order hi'.2 h
        omega
      · have := good_order hi.2 h
        omega
    have hU : (((G.biUnion (fun i => Finset.Ico (v i) (v (i + 1)))).card : ℕ) : ℤ) =
        ∑ i ∈ G, (v (i + 1) - v i) := by
      rw [Finset.card_biUnion hdisj]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hG, Finset.mem_filter, good] at hi
      have := hv i (Finset.mem_range.1 hi.1) hi.2.1
      rw [Int.card_Ico]
      omega
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [Int.card_Ico] at hsd
    have hsd' : (((Finset.Ico 0 jn \ G.biUnion (fun i => Finset.Ico (v i) (v (i + 1)))).card : ℕ) :
      ℤ)
        + ((G.biUnion (fun i => Finset.Ico (v i) (v (i + 1)))).card : ℤ) = max jn 0 := by
      have : (((jn - 0).toNat : ℕ) : ℤ) = max jn 0 := by omega
      rw [← this]
      exact_mod_cast hsd
    have hq : (0 : ℤ) ≤ q := by positivity
    have hqm : (q : ℤ) * (Crec.card : ℤ) ≤ (q : ℤ) * (max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i +
      1)) 0 +
        max (v m - jn) 0) := mul_le_mul_of_nonneg_left hC hq
    rw [hcard] at hqm
    omega

end AhlbergHoffman.Strict.Improvement.ExtractionColumnsAux
