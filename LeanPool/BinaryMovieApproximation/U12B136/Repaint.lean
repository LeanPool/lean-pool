/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B136.EdgeMove

/-! Transfer the ordered crossings of the *actual* painted ideal sample
through the actual finite grid experiment. This constructs the repaint from
its edges, including censored edges and both continued tails. -/

@[expose] public section
namespace U12B136
noncomputable section

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Boundary position in window coordinates after adding the left offset. -/
def absolEdge (L : ℝ) (p : OriginSpace) (i : ℤ) : ℝ := edge p.1 i-p.2+L
open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
/-- Recover nonnegative durations by differencing consecutive retimed edges. -/
def reClock (e : ℤ → ℝ) : Lengths := fun i=>(e (i+1)-e i).toNNReal

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem edge_of_reClock (e : ℤ → ℝ) (inc : StrictMono e) (i : ℤ) :
    edge (reClock e) i=e i-e 0 := by
  have c (i : ℤ) : (reClock e i:ℝ)=e (i+1)-e i :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (inc.monotone (by omega)))
  refine Int.inductionOn' (motive:=fun i=>edge (reClock e) i=e i-e 0) i 0 ?_ ?_ ?_
  · rw [edge_zero,sub_self]
  · intro n _ ih
    rw [edge_next,ih,c]
    ring
  · intro n _ ih
    have v := edge_next (reClock e) (n-1)
    rw [show n-1+1=n by omega,ih,c,show n-1+1=n by omega] at v
    linarith only [v]

open Classical Finset Set MeasureTheory A62U12.Ideal A62U12.Bridge in
open scoped NNReal ENNReal in
theorem repaint_from_epoch {h T L δ : ℝ} (hh : 0 < h) (T0 : 0 ≤ T)
    (ω : Epochs) (ok : strictEpochs T ω)
    (dev : ∀ t ∈ Icc 0 T, |(ticks T t ω : ℝ) * h - t| ≤ δ)
    (p : OriginSpace) (pg : good p.1) (pin : p ∈ inside)
    (guard : ∀ i, h + δ < |absolEdge L p i - L|)
    (long : ∀ i, 0 < absolEdge L p i → absolEdge L p i ≤ (ω.1 : ℝ) * h → h ≤ (p.1 i : ℝ)) :
    ∃ q : OriginSpace,good q.1 ∧ q∈inside ∧
      (∀ i,absolEdge L q i=move hh ω ok (absolEdge L p i)) ∧
      (∀ i,|absolEdge L q i-absolEdge L p i|≤h+δ) ∧
      ∀ b : Bool,∀ t : Icc 0 T,
        fullPlay T (frameTape (fun x=>paintAt true b p (x-L)) h,ω) t=
          paintAt true b q ((t:ℝ)-L) := by
  let f := absolEdge L p
  let e (i : ℤ) := move hh ω ok (f i)
  have err (i : ℤ) : |e i-f i|≤h+δ := moved_error hh T0 ω ok dev _
  have fd (i : ℤ) : f (i+1)=f i+(p.1 i:ℝ) := by unfold f absolEdge; rw [edge_next]; ring
  have inc : StrictMono e := by
    apply strictMono_int_of_lt_succ
    intro i
    have s := edge_strict pg (show i < i + 1 by omega)
    change move hh ω ok (f i)<move hh ω ok (f (i+1))
    apply moved_step_strict hh T0 ω ok (by dsimp [f,absolEdge];linarith only [s])
    intro pos fit
    have lr : f i≤(ω.1:ℝ)*h := by
      have l : f i≤f (i+1) := by rw [fd]; exact le_add_of_nonneg_right (by positivity)
      exact l.trans fit
    have v := long i pos lr
    rw [fd]
    linarith only [v]
  let s := reClock e
  let a := L-e 0
  let q : OriginSpace := (s,a)
  have ec (i : ℤ) : edge s i=e i-e 0 := edge_of_reClock e inc i
  have aq (i : ℤ) : absolEdge L q i=e i := by
    change edge s i-a+L=e i
    rw [ec]
    dsimp only [a]
    ring
  have qg : good s := by
    refine ⟨?_,?_,?_⟩
    · intro i
      exact Real.toNNReal_pos.mpr (sub_pos.mpr (inc (by omega)))
    · intro B
      obtain ⟨n,hn⟩ := pg.2.1 (B+e 0+p.2-L+(h+δ))
      refine ⟨n,?_⟩
      rw [ec]
      have z := (abs_le.mp (err n)).1
      dsimp [f,absolEdge] at z
      linarith only [hn,z]
    · intro B
      obtain ⟨n,hn⟩ := pg.2.2 (B+e 0+p.2-L-(h+δ))
      refine ⟨n,?_⟩
      rw [ec]
      have z := (abs_le.mp (err n)).2
      dsimp [f,absolEdge] at z
      linarith only [hn,z]
  have pi0 : f 0<L := by dsimp [f,absolEdge]; rw [edge_zero]; linarith only [pin.1]
  have pi1 : L<f 1 := by
    have eq : edge p.1 1=(p.1 0:ℝ) := by simpa [edge_zero] using edge_next p.1 0
    dsimp [f,absolEdge];rw [eq];linarith only [pin.2]
  have z0 := guard 0
  have z1 := guard 1
  change h+δ< |f 0-L| at z0
  change h+δ< |f 1-L| at z1
  rw [abs_of_neg (sub_neg.mpr pi0)] at z0
  rw [abs_of_pos (sub_pos.mpr pi1)] at z1
  have l : e 0<L := by linarith only [(abs_le.mp (err 0)).2,z0]
  have r : L<e 1 := by linarith only [(abs_le.mp (err 1)).1,z1]
  have qi : q∈inside := by
    change 0<a ∧ a<(s 0:ℝ)
    have ev : (s 0:ℝ)=e 1-e 0 := Real.coe_toNNReal _ (sub_nonneg.mpr (inc.monotone (by omega)))
    dsimp only [a];rw [ev];constructor <;> linarith only [l,r]
  refine ⟨q,qg,qi,aq,fun i=>by rw [aq]; exact err i,?_⟩
  intro b t
  change paintAt true b p ((ticks T t ω:ℝ)*h-L)=paintAt true b q ((t:ℝ)-L)
  let d := (ticks T t ω:ℝ)*h
  obtain ⟨i,⟨hi,hj⟩,_⟩ := owning_visit pg (p.2+(d-L))
  have u₁ : f i≤d := by dsimp [f,absolEdge];linarith only [hi]
  have u₂ : d<f (i+1) := by dsimp [f,absolEdge];linarith only [hj]
  have m₁ : e i≤(t:ℝ) := (moved_threshold hh ω ok t.property).mpr u₁
  have m₂ : (t:ℝ)<e (i+1) := lt_of_not_ge (fun h=>not_le_of_gt u₂
    ((moved_threshold hh ω ok t.property).mp h))
  calc
    _ = on b i := paint_owns pg b p.2 (d-L) hi hj
    _ = _ := (paint_owns qg b a ((t:ℝ)-L) (by rw [ec];dsimp [a];linarith only [m₁])
      (by rw [ec];dsimp [a];linarith only [m₂])).symm

end
end U12B136
