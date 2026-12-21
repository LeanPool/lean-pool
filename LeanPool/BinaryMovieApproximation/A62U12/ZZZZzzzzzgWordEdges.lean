/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzfGateValues

/-! Supports the binary-movie formalization, beginning with `dlen`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

open A62U12.Family
/-- Elapsed time between two consecutive decoded layers. -/
def dlen (T : ℝ) (m : Film) (n : ℕ) := layer T m (n+1)-layer T m n
/-- Apply a duration word starting at the specified decoded edge and its current color. -/
def edgeHits (T : ℝ) (m : Film) (n : ℕ) (ls : List Band) := hits T m (layer T m n) (on false
    (n:ℤ)) ls
theorem layer_le_cap (T : ℝ) (hT : 0 ≤ T) (m : Film) (n : ℕ) : layer T m n≤T := by
  cases n with
  | zero => exact hT
  | succ n =>
    have h : BddBelow (Set.range (probe T (layer T m n) m (on false (n+1:ℕ)))) :=
      ⟨0,by rintro _ ⟨q,rfl⟩;unfold probe;split <;> grind⟩
    exact (ciInf_le h (-1:ℚ)).trans_eq (by norm_num [probe])
theorem layer_le_step (T : ℝ) (hT : 0 ≤ T) (m : Film) : Monotone (layer T m) :=
  monotone_nat_of_le_succ fun n => seek_floor T _ (layer_le_cap T hT m n) m _
theorem dlen_nn (T : ℝ) (hT : 0 ≤ T) (m : Film) (n : ℕ) : 0≤dlen T m n := sub_nonneg.mpr
    (layer_le_step T hT m (Nat.le_succ n))
theorem edge_head (T : ℝ) (m : Film) (n : ℕ) (q : Band) (l : List Band) :
    edgeHits T m n (q :: l) ↔
      layer T m (n + 1) < T ∧ dlen T m n ∈ q.2 ∧ dlen T m n ≤ q.1 ∧ edgeHits T m (n + 1) l := by
  have par : on false ((n + 1 : ℕ) : ℤ) = !on false (n : ℤ) := by push_cast; apply on_next
  simp only [edgeHits, hits, dlen, layer, par]
theorem edge_interval (T : ℝ) (m : Film) (n : ℕ) (l r : ℝ) (ls : List Band) :
    edgeHits T m n (spanBand l r :: ls) ↔
      layer T m (n + 1) < T ∧ dlen T m n ∈ Ioc l r ∧ edgeHits T m (n + 1) ls :=
  by rw [edge_head]; simp only [spanBand, mem_Ioc]; tauto
/-- The next `k` pairs of decoded durations meet the short and long bins, respectively. -/
def pairsFit (T : ℝ) (m : Film) (n k : ℕ) (u v z : ℝ) :=
  ∀ i : ℕ,i<k → dlen T m (n+2*i)∈Ioc 0 z ∧ dlen T m (n+2*i+1)∈Ioc u v
theorem pairs_step (T : ℝ) (m : Film) (n k : ℕ) (u v z : ℝ) :
    pairsFit T m n (k + 1) u v z ↔
      dlen T m n ∈ Ioc 0 z ∧ dlen T m (n + 1) ∈ Ioc u v ∧ pairsFit T m (n + 2) k u v z := by
  constructor
  · intro h; have z0 := h 0 (Nat.zero_lt_succ _)
    refine ⟨by simpa using z0.1, by simpa using z0.2, ?_⟩
    intro i hi; have ss := h (i + 1) (by omega);
    rwa [show n + 2 * (i + 1) = n + 2 + 2 * i by omega] at ss
  · rintro ⟨a, b, t⟩ i hi;
    cases i with
    | zero => simpa using And.intro a b
    | succ i => rw [show n + 2 * (i + 1) = n + 2 + 2 * i by omega]; exact t i (by omega)
theorem edge_pairs (T : ℝ) (hT : 0 ≤ T) (m : Film) (n k : ℕ) (u v z : ℝ) :
    (layer T m n<T ∧ edgeHits T m n (flankWord u v z
      k)) ↔ layer T m (n+2*k)<T ∧ pairsFit T m n k u v z := by
  induction k generalizing n with
  | zero => simp [flankWord,edgeHits,hits,pairsFit]
  | succ k ih =>
    simp only [flankWord,edge_interval,pairs_step]
    have e:=ih (n+2)
    have b:=layer_le_step T hT m
    have last:n+2*(k+1)=n+2+2*k:=by omega
    rw [last];constructor
    · rintro ⟨_,_,x,p,q,h⟩
      have j:=e.mp ⟨p,h⟩;exact ⟨j.1,x,q,j.2⟩
    · rintro ⟨zL,x,q,zR⟩
      have j:=e.mpr ⟨zL,zR⟩
      exact ⟨(b (by omega : n≤n+2)).trans_lt j.1,(b (by omega : n+1≤n+2)).trans_lt j.1,x,j.1,q,j.2⟩
theorem left_word (T : ℝ) (hT : 0 ≤ T) (m : Film) (k : ℕ) (u v z : ℝ) (F : Set ℝ) :
    hits T m 0 false ((v,F)::flankWord u v z k) ↔
    layer T m (1+2*k)<T ∧ layer T m 1∈F ∩ Icc 0 v ∧ pairsFit T m 1 k u v z := by
  change edgeHits T m 0 _ ↔ _;rw [edge_head]
  have e:=edge_pairs T hT m 1 k u v z
  have z0 : dlen T m 0=layer T m 1:=sub_zero _
  rw [z0];have nn:=layer_nonneg hT m 1
  change _ ↔ _ ∧ (_ ∧ _ ∧ _) ∧ _;tauto
theorem right_word (T : ℝ) (hT : 0 ≤ T) (m : Film) (k : ℕ) (u v z l r : ℝ) (F : Set ℝ) :
    hits T m 0 false ((u, F) :: spanBand l r :: spanBand u v :: flankWord u v z k) ↔
      layer T m (3 + 2 * k) < T ∧
        layer T m 1 ∈ F ∩ Icc 0 u ∧
          dlen T m 1 ∈ Ioc l r ∧ dlen T m 2 ∈ Ioc u v ∧ pairsFit T m 3 k u v z := by
  change edgeHits T m 0 _ ↔ _; rw [edge_head, edge_interval, edge_interval]
  have e := edge_pairs T hT m 3 k u v z; have z0 : dlen T m 0 = layer T m 1 := sub_zero _
  rw [z0]; have nn := layer_nonneg hT m 1
  have q1 := layer_le_step T hT m (by decide : 1 ≤ 3)
  have q2 := layer_le_step T hT m (by decide : 2 ≤ 3)
  change _ ↔ _ ∧ (_ ∧ _ ∧ _) ∧ _
  constructor
  · rintro ⟨_, f, c, _, v1, h3, v2, h⟩; have q := e.mp ⟨h3, h⟩;
    exact ⟨q.1, ⟨f, nn, c⟩, v1, v2, q.2⟩
  · rintro ⟨h3, ⟨f, _, c⟩, v1, v2, p⟩; have q := e.mpr ⟨h3, p⟩
    exact ⟨q1.trans_lt q.1, f, c, q2.trans_lt q.1, v1, q.1, v2, q.2⟩

end A62U12.Ideal
