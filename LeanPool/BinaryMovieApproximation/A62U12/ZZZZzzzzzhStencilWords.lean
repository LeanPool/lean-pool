/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzgWordEdges

/-! Supports the binary-movie formalization, beginning with `cellA_iff`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal


open A62U12.Family
theorem cellA_iff (k : ℕ) (j : ℤ) : (false,j)∈cells k ↔ -(k:ℤ)≤j ∧ j≤(k:ℤ)+1 := by
  simp only [cells, selected, Finset.mem_union, Finset.mem_map]
  change ((∃ a ∈ flankA k, (false, a) = (false, j)) ∨
    ∃ a ∈ insert 0 (flankB k), (true, a) = (false, j)) ↔ -(k : ℤ) ≤ j ∧ j ≤ (k : ℤ) + 1
  simp [flankA, flankB]
theorem cellB_iff (k : ℕ) (j : ℤ) : (true,j)∈cells k ↔ -(k:ℤ)≤j ∧ j≤(k:ℤ) := by
  simp only [cells, selected, Finset.mem_union, Finset.mem_map]
  change ((∃ a ∈ flankA k, (false, a) = (true, j)) ∨
    ∃ a ∈ insert 0 (flankB k), (true, a) = (true, j)) ↔ -(k : ℤ) ≤ j ∧ j ≤ (k : ℤ)
  simp [flankA, flankB]
theorem past_dur (T : ℝ) (hT : 0 ≤ T) (m : Film) (j : ℤ) (hj : j ≤ 0) :
    (halfDur (pastEdge T m) j:ℝ)=dlen T m (-j).toNat := by
  have e : (1-j).toNat=(-j).toNat+1:=by omega
  have f : 1-(j+1)= -j:=by ring
  simp only [halfDur,pastEdge,e,f,neg_sub_neg];exact Real.coe_toNNReal _ (dlen_nn T hT m _)
theorem future_dur (T : ℝ) (hT : 0 ≤ T) (m : Film) (j : ℤ) (hj : 0 ≤ j) :
    (halfDur (nextEdge T m) j:ℝ)=dlen T m j.toNat := by
  have e : (j+1).toNat=j.toNat+1:=by omega
  simp only [halfDur,nextEdge,e];exact Real.coe_toNNReal _ (dlen_nn T hT m _)
theorem past_test (T : ℝ) (hT : 0 ≤ T) (m : Film) (p : ℤ) (hp : p ≤ 0) (l r : ℝ) :
    halfDur (pastEdge T m) p∈times l r ↔ dlen T m (-p).toNat∈Ioc l r := by
  change (_<_ ∧ _≤_) ↔ (_<_ ∧ _≤_);rw [past_dur T hT m p hp]
theorem next_test (T : ℝ) (hT : 0 ≤ T) (m : Film) (p : ℤ) (hp : 0 ≤ p) (l r : ℝ) :
    halfDur (nextEdge T m) p∈times l r ↔ dlen T m p.toNat∈Ioc l r := by
  change (_<_ ∧ _≤_) ↔ (_<_ ∧ _≤_);rw [future_dur T hT m p hp]
theorem left_decode (k : ℕ) (u v z T : ℝ) (hT : 0 ≤ T) (J : Set ℝ≥0) (m : Film) :
    m∈leftRead k u v z T J ↔ layer T m (1+2*k)<T ∧ pairsFit T m 1 k u v z := by
  have bound : -T<pastEdge T m (startIx k) ↔ layer T m (1+2*k)<T := by
    unfold pastEdge startIx;rw [neg_lt_neg_iff,show (1- -2*(k:ℤ)).toNat=1+2*k by omega]
  change (_ ∧ _) ↔ _;rw [bound];apply and_congr_right;intro _
  constructor
  · intro test i hi
    let j : ℤ:= -(i:ℤ)-1
    have hj : j≠0:=by dsimp [j];omega
    have hb:=test (true,j) ((cellB_iff ..).mpr (by dsimp [j];omega)) (by simp [atIx,j];omega)
    have ha:=test (false,j) ((cellA_iff ..).mpr (by dsimp [j];omega)) (by simp [atIx,j];omega)
    have ha' : halfDur (pastEdge T m) (2*j) ∈ times u v := by simpa [atIx,gateCells] using ha
    have hb' : halfDur (pastEdge T m) (2*j+1) ∈ times 0 z := by simpa [atIx,gateCells,hj] using hb
    have aa:=(past_test T hT m (2*j) (by dsimp [j];omega) u v).mp ha'
    have bb:=(past_test T hT m (2*j+1) (by dsimp [j];omega) 0 z).mp hb'
    rw [show (-(2*j)).toNat=1+2*i+1 by dsimp [j];omega] at aa
    rw [show (-(2*j+1)).toNat=1+2*i by dsimp [j];omega] at bb
    exact ⟨bb,aa⟩
  · intro fit i mem lt
    obtain ⟨c,j⟩:=i;cases c
    · have ij:=(cellA_iff ..).mp mem
      replace lt : 2 * j < 0 := by
        simpa [atIx] using lt
      let n:=(-j-1).toNat
      have t:=(fit n (by dsimp [n];omega)).2
      simp only [atIx,gateCells,Bool.false_eq_true,ite_false,add_zero]
      rw [past_test T hT m _ lt.le,show (-(2*j)).toNat=1+2*n+1 by dsimp [n];omega]
      exact t
    · have ij:=(cellB_iff ..).mp mem
      change 2*j+1<0 at lt
      let n:=(-j-1).toNat
      have t:=(fit n (by dsimp [n];omega)).1
      have sx : halfDur (pastEdge T m) (2*j+1) ∈ times 0 z := by
        rw [past_test T hT m _ lt.le,show (-(2*j+1)).toNat=1+2*n by dsimp [n];omega]
        exact t
      simpa [atIx,gateCells,show j≠0 by omega] using sx
theorem right_decode (k : ℕ) (u v z T l r : ℝ) (hT : 0 ≤ T) (m : Film) :
    m∈rightRead k u v z T (times l r) ↔ m 0=false ∧ layer T m (3+2*k)<T ∧
      dlen T m 1∈Ioc l r ∧ dlen T m 2∈Ioc u v ∧ pairsFit T m 3 k u v z := by
  have bound : nextEdge T m (stopIx k)=layer T m (3+2*k) := by unfold nextEdge stopIx;congr 1;omega
  change (_ ∧ _ ∧ _) ↔ _;rw [bound];apply and_congr_right;intro _;apply and_congr_right;intro _
  constructor
  · intro h
    have av (n : ℤ) (hn : 0<n) (nk : n≤(k:ℤ)+1) :
        dlen T m (2*n).toNat∈Ioc u v := by
      apply (next_test T hT m _ (by omega) _ _).mp
      have H := h (false,n) ((cellA_iff ..).mpr (by omega)) (by simp [atIx];omega)
      simpa [atIx,gateCells] using H
    have bv (n : ℤ) (hn : 0≤n) (nk : n≤(k:ℤ)) :
        dlen T m (2*n+1).toNat∈(if n=0 then Ioc l r else Ioc 0 z) := by
      have t:=h (true,n) ((cellB_iff ..).mpr (by omega)) (by change 0<2*n+1;omega)
      by_cases eq : n=0
      · simp only [eq,ite_true];subst n
        apply (next_test T hT m _ (by omega) l r).mp
        simpa [atIx,gateCells] using t
      · simp only [eq,ite_false]
        apply (next_test T hT m _ (by omega) 0 z).mp
        simpa [atIx,gateCells,eq] using t
    refine ⟨by simpa using bv 0 le_rfl (by omega),by simpa using av 1 (by norm_num) (by omega),?_⟩
    intro i hi
    have bb:=bv ((i:ℤ)+1) (by omega) (by omega)
    have aa:=av ((i:ℤ)+2) (by omega) (by omega)
    rw [ite_eq_right (by omega : (i:ℤ)+1≠0),show (2*((i:ℤ)+1)+1).toNat=3+2*i by omega] at bb
    rw [show (2*((i:ℤ)+2)).toNat=3+2*i+1 by omega] at aa
    exact ⟨bb,aa⟩
  · rintro ⟨cen,a,fit⟩ ⟨c,n⟩ mem ht
    cases c
    · have ix:=(cellA_iff ..).mp mem
      replace ht : 0 < n := by
        simpa [atIx] using ht
      simp only [atIx,gateCells,Bool.false_eq_true,ite_false,add_zero]
      rw [next_test T hT m (2*n) (by omega)]
      by_cases h : n=1
      · subst n;exact a
      · let i:=(n-2).toNat;have q:=(fit i (by dsimp [i];omega)).2
        rw [show (2*n).toNat=3+2*i+1 by dsimp [i];omega];exact q
    · have ix:=(cellB_iff ..).mp mem
      change 0<2*n+1 at ht
      by_cases h : n=0
      · subst n
        simpa [atIx,gateCells] using (next_test T hT m 1 (by norm_num) l r).mpr cen
      · have q : halfDur (nextEdge T m) (2*n+1) ∈ times 0 z := by
          let i:=(n-1).toNat
          rw [next_test T hT m _ ht.le,show (2*n+1).toNat=3+2*i by dsimp [i];omega]
          exact (fit i (by dsimp [i];omega)).1
        simpa [atIx,gateCells,h] using q

end A62U12.Ideal
