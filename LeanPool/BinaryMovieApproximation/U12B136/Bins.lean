/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B136.Repaint
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzWindowSignal

/-! Stability of the original decoded, guarded bin event on the actual
ideal suspension sample and its clipped deterministic grid playback. -/

@[expose] public section
namespace U12B136
noncomputable section

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Boundary time relative to the offset of the stationary observation origin. -/
def physEdge (p : OriginSpace) (i : ℤ) : ℝ := edge p.1 i-p.2

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Set of temporal endpoints used in the bin stability estimate. -/
def ends (L R u : ℝ) : Finset ℝ := {-L,0,u,R}
open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Duration cut values at which a bin assignment can change. -/
def cuts (u v z l r : ℝ) : Finset ℝ := {0,u,v,z,l,r}
open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Origins with a boundary or duration too close to a critical cut in the working window. -/
def binBad (L R W u v z l r d : ℝ) : Set OriginSpace :=
  boundaryBad (Icc (-L) (W-L)) (ends L R u) (cuts u v z l r) d

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
theorem end_far {L R W u v z l r d : ℝ} {p : OriginSpace}
    (ng : p ∉ binBad L R W u v z l r d) (i : ℤ) (c : ℝ) (hc : c ∈ ends L R u) :
    d< |physEdge p i-c| := by
  by_contra! no
  have h : p∈strike (timeBand c d) univ i := by
    change physEdge p i∈Icc (c-d) (c+d) ∧ p.1 i∈(Set.univ:Set ℝ≥0)
    have e := abs_le.mp no
    exact ⟨⟨by linarith only [e.1],by linarith only [e.2]⟩,mem_univ _⟩
  apply ng
  exact Or.inl (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,mem_iUnion.mpr ⟨i,h⟩⟩⟩)

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
theorem cut_far {L R W u v z l r d : ℝ} {p : OriginSpace}
    (ng : p ∉ binBad L R W u v z l r d) (i : ℤ) (inside : physEdge p i ∈ Icc (-L) (W - L))
    (c : ℝ) (hc : c ∈ cuts u v z l r) : d< |(p.1 i:ℝ)-c| := by
  by_contra! no
  have h : p∈strike (Icc (-L) (W-L)) (dwellBand c d) i := by
    change physEdge p i∈Icc (-L) (W-L) ∧ (p.1 i:ℝ)∈Icc (c-d) (c+d)
    have e := abs_le.mp no
    exact ⟨inside,⟨by linarith only [e.1],by linarith only [e.2]⟩⟩
  apply ng
  exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,mem_iUnion.mpr ⟨i,h⟩⟩⟩)

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
theorem signs_unchanged {x y c d : ℝ} (err : |y - x| ≤ d) (away : d < |x - c|) :
    (x≤c ↔ y≤c) ∧ (x<c ↔ y<c) := by
  have e := abs_le.mp err
  by_cases s : x≤c
  · have a := away
    rw [abs_of_nonpos (sub_nonpos.mpr s)] at a
    have d0 : 0≤d := (abs_nonneg _).trans err
    have p : x<c := by linarith only [a,d0]
    have q : y<c := by linarith only [a,e.2]
    simp [s,p,q,q.le]
  · have p := lt_of_not_ge s
    have a := away
    rw [abs_of_pos (sub_pos.mpr p)] at a
    have q : c<y := by linarith only [a,e.1]
    simp [s,not_le_of_gt q,not_lt_of_ge p.le,not_lt_of_ge q.le]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Test the central residual time, unclipped exterior edges and specified duration bins on the
underlying lengths. -/
def edgeTest (p : OriginSpace) (k : ℕ) (u v z L R : ℝ) (J : Set ℝ≥0) : Prop :=
  physEdge p 1≤u ∧ -L<physEdge p (startIx k) ∧ physEdge p (stopIx k)<R ∧ p.1∈specified k u v z J

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
theorem actual_edge_test {L R : ℝ} (L0 : 0 ≤ L) (R0 : 0 ≤ R) {p : OriginSpace}
    (pg : good p.1) (pi : p ∈ inside) (k : ℕ) (u v z : ℝ) (J : Set ℝ≥0) (b : Bool) :
    paintAt true b p∈directed k u v z L R J ↔ b=false ∧ edgeTest p k u v z L R J := by
  have color : paintAt true b p 0=b := origin_color b pg pi
  have idx : startIx k≤1 ∧ (1:ℤ)≤stopIx k := by unfold startIx stopIx;omega
  constructor
  · rintro ⟨f,first,lo,hi,marks⟩
    have bc : b=false := color.symm.trans f
    subst b
    rw [decoded_paint L0 R0 pg pi,clipped,lt_max_iff] at lo
    have l : -L<physEdge p (startIx k) :=
      (lo.resolve_left (lt_irrefl _)).trans_le (min_le_right _ _)
    rw [decoded_paint L0 R0 pg pi,clipped,max_lt_iff] at hi
    have h : physEdge p (stopIx k)<R := (min_lt_iff.mp hi.2).resolve_left (lt_irrefl _)
    rw [decoded_agrees L0 R0 pg pi l h idx.1 idx.2] at first
    exact ⟨rfl,first,l,h,(reads_flanks L0 R0 pg pi l h).mp marks⟩
  · rintro ⟨rfl,first,l,h,marks⟩
    refine ⟨color,?_,?_,?_,(reads_flanks L0 R0 pg pi l h).mpr marks⟩
    · rw [decoded_agrees L0 R0 pg pi l h idx.1 idx.2];exact first
    · rw [decoded_agrees L0 R0 pg pi l h le_rfl (idx.1.trans idx.2)];exact l
    · rw [decoded_agrees L0 R0 pg pi l h (idx.1.trans idx.2) le_rfl];exact h

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
theorem test_stable_under_edges {L R W u v z l r d : ℝ} (WT : L + R ≤ W)
    {p q : OriginSpace} (pg : good p.1)
    (ng : p ∉ binBad L R W u v z l r d) (k : ℕ)
    (err : ∀ i, |physEdge q i - physEdge p i| ≤ d / 2) :
    edgeTest p k u v z L R (times l r) ↔ edgeTest q k u v z L R (times l r) := by
  have d0 : 0≤d := by linarith only [(abs_nonneg _).trans (err 0)]
  have near (i : ℤ) (c : ℝ) (hc : c∈ends L R u) :=
    signs_unchanged ((err i).trans (by linarith : d/2≤d)) (end_far ng i c hc)
  have width (i : ℤ) : |(q.1 i:ℝ)-(p.1 i:ℝ)|≤d := by
    have eqp : physEdge p (i+1)=physEdge p i+(p.1 i:ℝ) := by unfold physEdge;rw [edge_next];ring
    have eqq : physEdge q (i+1)=physEdge q i+(q.1 i:ℝ) := by unfold physEdge;rw [edge_next];ring
    have a := abs_le.mp (err i)
    have b := abs_le.mp (err (i+1))
    rw [eqq,eqp] at b
    rw [abs_le];constructor <;> linarith only [a.1,a.2,b.1,b.2]
  have m₁ : (physEdge p 1≤u) ↔ physEdge q 1≤u := (near 1 u (by simp [ends])).1
  have m₂ : -L<physEdge p (startIx k) ↔ -L<physEdge q (startIx k) := by
    have e := (near (startIx k) (-L) (by simp [ends])).1
    exact not_le.symm.trans ((not_congr e).trans not_le)
  have m₃ : physEdge p (stopIx k)<R ↔ physEdge q (stopIx k)<R :=
    (near (stopIx k) R (by simp [ends])).2
  have G (ll : -L<physEdge p (startIx k)) (rr : physEdge p (stopIx k)<R) :
      p.1∈specified k u v z (times l r) ↔ q.1∈specified k u v z (times l r) := by
    change (∀ i∈(↑(selected (flankA k) (insert 0 (flankB k))) : Set Ix),
      p.1 (atIx i)∈gateCells u v z (times l r) i) ↔
        (∀ i∈(↑(selected (flankA k) (insert 0 (flankB k))) : Set Ix),
      q.1 (atIx i)∈gateCells u v z (times l r) i)
    have each (i : Ix) (hi : i∈selected (flankA k) (insert 0 (flankB k))) :
        p.1 (atIx i)∈gateCells u v z (times l r) i ↔
          q.1 (atIx i)∈gateCells u v z (times l r) i := by
      obtain ⟨a,b⟩ := active_ix k i hi
      have low := (edge_strict pg).monotone a
      have high := (edge_strict pg).monotone (show atIx i≤stopIx k by omega)
      have I : physEdge p (atIx i)∈Icc (-L) (W-L) := by
        unfold physEdge at ll rr ⊢
        exact ⟨by linarith only [ll,low],by linarith only [rr,WT,high]⟩
      have prop (a b : ℝ) (ac : a∈cuts u v z l r) (bc : b∈cuts u v z l r) :
          p.1 (atIx i)∈times a b ↔ q.1 (atIx i)∈times a b := by
        have x := (signs_unchanged (width (atIx i)) (cut_far ng (atIx i) I a ac)).1
        have y := (signs_unchanged (width (atIx i)) (cut_far ng (atIx i) I b bc)).1
        change (a<(p.1 (atIx i):ℝ) ∧ (p.1 (atIx i):ℝ)≤b) ↔ _
        exact and_congr (not_le.symm.trans ((not_congr x).trans not_le)) y
      cases h : i.1
      · simpa only [gateCells,h,Bool.false_eq_true,
          ite_false] using prop u v (by simp [cuts]) (by simp [cuts])
      · by_cases inn : i.2=0
        · simpa only [gateCells,h,ite_true,inn] using prop l r (by simp [cuts]) (by simp [cuts])
        · simpa only [gateCells,h,ite_true,inn,
            ite_false] using prop 0 z (by simp [cuts]) (by simp [cuts])
    exact ⟨fun p i hi=>(each i hi).mp (p i hi),fun q i hi=>(each i hi).mpr (q i hi)⟩
  constructor
  · rintro ⟨f,left,right,mark⟩
    exact ⟨m₁.mp f,m₂.mp left,m₃.mp right,(G left right).mp mark⟩
  · rintro ⟨f,left,right,mark⟩
    have l := m₂.mpr left
    have r := m₃.mpr right
    exact ⟨m₁.mpr f,l,r,(G l r).mpr mark⟩

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Frame sequence obtained by sampling the shifted, painted movie at spacing `h`. -/
def launch (h L : ℝ) (b : Bool) (p : OriginSpace) : ℕ→Bool :=
  frameTape (fun t=>paintAt true b p (t-L)) h

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge A62U12.Family A62U12.Path in
open scoped NNReal ENNReal in
/-- Both directions of stability for the original test, under its actual
clock displacement and the actual Campbell-exclusion event. No matching of
crossings or decoded equivalent gate is a hypothesis. -/
theorem actual_clipped_bin_stable {h L R W δ : ℝ} (hh : 0 < h) (L0 : 0 ≤ L) (R0 : 0 ≤ R)
    (margin : L + R + δ ≤ W) (ω : Epochs) (ok : strictEpochs (L + R) ω)
    (dev : ∀ t ∈ Icc 0 (L + R), |(ticks (L + R) t ω : ℝ) * h - t| ≤ δ)
    (p : OriginSpace) (pg : good p.1) (pi : p ∈ inside)
    (k : ℕ) (u v z l r : ℝ)
    (ng : p ∉ binBad L R W u v z l r (2 * (h + δ))) (b : Bool) :
    (takeFrames ⌊W/h⌋₊ (launch h L b p),ω)∈limited ⌊W/h⌋₊ (L+R)
        (windowTest k u v z L R (times l r)) ↔
      paintAt true b p∈directed k u v z L R (times l r) := by
  let T := L+R
  let D := h+δ
  have T0 : 0≤T := add_nonneg L0 R0
  have e := dev T ⟨T0,le_rfl⟩
  rw [ticks_end T0] at e
  have δ0 : 0≤δ := (abs_nonneg _).trans e
  have D0 : 0≤D := by dsimp [D];linarith only [hh,δ0]
  have size : (ω.1:ℝ)*h≤W := by have a := (abs_le.mp e).2;dsimp [T] at *;linarith only [margin,a]
  have noOverflow : ω.1≤⌊W/h⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hh).mpr size)
  have guard (i : ℤ) : D< |absolEdge L p i-L| := by
    have g := end_far ng i 0 (by simp [ends])
    dsimp [absolEdge,physEdge] at *
    rw [add_sub_cancel_right]
    rw [sub_zero] at g
    exact (by linarith only [D0] : D≤2*(h+δ)).trans_lt g
  have long (i : ℤ) (lt : 0<absolEdge L p i) (inW : absolEdge L p i≤(ω.1:ℝ)*h) :
      h≤(p.1 i:ℝ) := by
    have I : physEdge p i∈Icc (-L) (W-L) := by
      dsimp [absolEdge,physEdge] at *
      exact ⟨by linarith only [lt],by linarith only [inW,size]⟩
    have g := cut_far ng i I 0 (by simp [cuts])
    rw [sub_zero,abs_of_nonneg (by positivity)] at g
    linarith only [g,hh,δ0]
  obtain ⟨q,qg,qi,_,gap,paint⟩ := repaint_from_epoch hh T0 ω ok dev p pg pi guard long
  have eq : fullPlay T (launch h L b p,ω)=readWindow id (-L) T (paintAt true b q) := by
    funext t
    have res := paint b t
    change fullPlay T (launch h L b p,ω) t=paintAt true b q ((t:ℝ)+(-L))
    rw [show (t:ℝ)+(-L)=(t:ℝ)-L by ring]
    exact res
  change (ω.1≤⌊W/h⌋₊ ∧ finitePlay ⌊W/h⌋₊ T (takeFrames ⌊W/h⌋₊ (launch h L b p),ω)
    ∈windowTest k u v z L R (times l r)) ↔ _
  rw [no_extrapolation _ _ _ _ noOverflow,eq,and_iff_right noOverflow]
  change paintAt true b q∈readWindow id (-L) (L+R) ⁻¹' windowTest k u v z L R (times l r) ↔ _
  rw [window_preimage _ _ _ _ _ _ _ L0 R0,actual_edge_test L0 R0 qg qi,actual_edge_test L0 R0 pg pi]
  refine and_congr_right (fun _=>(test_stable_under_edges
    (by linarith only [margin,δ0]) pg ng k ?_).symm)
  intro i
  have y := gap i
  change |physEdge q i+L-(physEdge p i+L)|≤h+δ at y
  rw [show physEdge q i+L-(physEdge p i+L)=physEdge q i-physEdge p i by ring] at y
  exact y.trans_eq (by ring)

end
end U12B136
