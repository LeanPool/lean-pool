/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzbRationalVariation

/-! A finite-variation rational trace is one-sided locally constant, in
the discrete state space, at every *real* cut. Maximizing a finite mesh in
an open interval forces constant rational germs at both ends. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open Set MeasureTheory
open scoped ENNReal
variable {S : Type*}
/-- Final rational sample time, defaulting to `a` for an empty list. -/
def terminalQ (a : ℚ) : List ℚ→ℚ
  | [] => a
  | b::l => terminalQ b l
theorem terminal_mem (a : ℚ) (l : List ℚ) : terminalQ a l∈a::l := by
  induction l generalizing a with
  | nil => simp [terminalQ]
  | cons b l ih => exact List.mem_cons_of_mem _ (ih b)
theorem le_terminal (a : ℚ) (l : List ℚ) (sl : (a::l).Pairwise (· < ·)) :
    ∀ q∈a::l,q≤terminalQ a l := by
  induction l generalizing a with
  | nil => simp [terminalQ]
  | cons b l ih =>
    intro q h;rcases List.mem_cons.mp h with rfl|h
    · exact ((List.pairwise_cons.mp sl).1 b List.mem_cons_self).le.trans (ih b sl.of_cons b
      List.mem_cons_self)
    · exact ih b sl.of_cons q h
theorem edges_snoc (f : ℚ → S) (a b : ℚ) (l : List ℚ) :
    edges f a (l++[b])=edges f a l+delta (f (terminalQ a l)) (f b) := by
  induction l generalizing a with
  | nil => simp [edges,terminalQ]
  | cons t l ih => simp [edges,terminalQ,ih,add_assoc]
/-- The state equals `x` at every rational probe in some interval immediately to the right. -/
def rightGerm (f : ℝ → S) (a : ℝ) (x : S) := ∃ b : ℚ, a < b ∧ ∀ q : ℚ,a<q→q<b→f q=x
/-- The state equals `x` at every rational probe in some interval immediately to the left. -/
def leftGerm (f : ℝ → S) (b : ℝ) (x : S) := ∃ a : ℚ, (a : ℝ) < b ∧ ∀ q : ℚ,a<q→(q:ℝ)<b→f q=x
theorem interval_germs (f : ℝ → S) (good : rationalGood f) (a b : ℝ) (ab : a < b) :
    (∃ x,rightGerm f a x) ∧ (∃ y,leftGerm f b y) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (|a|+|b|)
  obtain ⟨B,hB⟩ := good n
  let valid (x : ℚ) (l : List ℚ) := (x::l).Pairwise (·<·) ∧ ∀ q∈x::l,a<(q:ℝ) ∧ (q:ℝ)<b
  let cost (x : ℚ) (l : List ℚ) := edges (fun q => f q) x l
  have cap (x l) (ok : valid x l) : cost x l≤B := by
    let i := (x::l).toFinset
    have bound (q : ℚ) (h : q∈i) : -(n:ℚ)≤q ∧ q≤n := by
      have hh := ok.2 q (List.mem_toFinset.mp h)
      have le : -(n:ℝ)≤(q:ℝ) := by linarith [neg_abs_le a,abs_nonneg b]
      have ge : (q:ℝ)≤(n:ℝ) := by linarith [le_abs_self b,abs_nonneg a]
      exact_mod_cast And.intro le ge
    have e : qgrid n i=x::l := by
      unfold qgrid;rw [Finset.filter_eq_self.mpr bound]
      exact (List.toFinset_sort (·≤·) ok.1.nodup).mpr (ok.1.imp (fun h => le_of_lt h))
    have h := hB i;unfold gridCost at h;rw [e] at h
    have c := (Nat.cast_le (α:=ℝ≥0∞)).mp h
    simp only [edges] at c;dsimp [cost];omega
  let P (k : ℕ) := ∃ x l,valid x l ∧ cost x l=k
  obtain ⟨z,az,zb⟩ := exists_rat_btwn ab
  have base : P 0 := ⟨z,[],by simp [valid,az,zb],rfl⟩
  obtain ⟨x,l,ok,maxeq⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le B) base
  have best (u v) (uv : valid u v) : cost u v ≤ cost x l := by
    rw [maxeq];exact Nat.le_findGreatest (cap u v uv) ⟨u,v,uv,rfl⟩
  have xx := ok.2 x List.mem_cons_self
  let y := terminalQ x l
  have yy := ok.2 y (terminal_mem x l)
  constructor
  · refine ⟨f x,x,xx.1,?_⟩
    intro q aq qx;by_contra hne
    have v : valid q (x::l) := by
      refine ⟨List.pairwise_cons.mpr ⟨?_,ok.1⟩,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact qx
        · exact qx.trans ((List.pairwise_cons.mp ok.1).1 r h)
      · intro r hr;rcases List.mem_cons.mp hr with rfl|h
        · exact ⟨aq,lt_trans (by exact_mod_cast qx) xx.2⟩
        · exact ok.2 r h
    have h := best q (x::l) v;simp [cost,edges,delta,hne] at h
  · refine ⟨f y,y,yy.2,?_⟩
    intro q yq qb;by_contra hne
    have v : valid x (l++[q]) := by
      change ((x::l)++[q]).Pairwise (·<·) ∧ ∀ r∈(x::l)++[q],_
      refine ⟨List.pairwise_append.mpr ⟨ok.1,by simp,?_⟩,?_⟩
      · intro r hr z hz;have e : z=q := by simpa using hz
        exact e ▸ lt_of_le_of_lt (le_terminal x l ok.1 r hr) yq
      · intro r hr;rcases List.mem_append.mp hr with h|h
        · exact ok.2 r h
        · have e : r=q := by simpa using h
          exact e ▸ ⟨lt_trans yy.1 (by exact_mod_cast yq),qb⟩
    have h := best x (l++[q]) v
    simp only [cost,edges_snoc] at h
    have ne : f (terminalQ x l)≠f q := Ne.symm hne
    simp [delta,ne] at h
theorem right_unique {f : ℝ → S} {t : ℝ} {x y : S} (hx : rightGerm f t x) (hy : rightGerm f t y) :
    x=y := by
  obtain ⟨b,hb,ub⟩ := hx;obtain ⟨c,hc,uc⟩ := hy
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (lt_min hb hc)
  exact (ub q lo (by exact_mod_cast (lt_of_lt_of_le hi (min_le_left _ _)))).symm.trans
    (uc q lo (by exact_mod_cast (lt_of_lt_of_le hi (min_le_right _ _))))
end A62U12.Path
