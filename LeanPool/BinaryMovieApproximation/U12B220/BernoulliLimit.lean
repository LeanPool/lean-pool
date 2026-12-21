/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.EventEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.LiminfLimsup

/-! Interior continuity including y=1, and the actual x↓0<y
divergence needed to pass a finite entropy budget through two limits. -/

@[expose] public section
namespace U12B220
open Set Filter MeasureTheory U12B203
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem atom_expand {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 < q) :
    atomPrice p q=p*Real.log p-p*Real.log q := by
  rcases p0.eq_or_lt with r|r
  · subst p
    simp [atomPrice]
  · rw [atomPrice,Real.log_div r.ne' q0.ne',mul_sub]

open scoped Classical in
theorem bern_expand {x y : ℝ} (x0 : 0 < x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    bernPrice y x=y*Real.log y+(1-y)*Real.log (1-y)-y*Real.log x-(1-y)*Real.log (1-x) := by
  rw [bernPrice,atom_expand y0 x0,atom_expand (sub_nonneg.mpr y1) (sub_pos.mpr x1)]
  ring

open scoped Classical in
theorem bern_tendsto_positive {ι : Type*} {F : Filter ι} {x y : ℝ} {X Y : ι → ℝ}
    (xx : Tendsto X F (𝓝 x)) (yy : Tendsto Y F (𝓝 y))
    (x0 : 0 < x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (bounds : ∀ᶠ i in F, Y i ∈ Icc 0 1) :
    Tendsto (fun i=>bernPrice (Y i) (X i)) F (𝓝 (bernPrice y x)) := by
  have ay := (Real.continuous_mul_log.continuousAt (x:=y)).tendsto.comp yy
  have cy := (tendsto_const_nhds (x:=(1:ℝ))).sub yy
  have ay' := (Real.continuous_mul_log.continuousAt (x:=1-y)).tendsto.comp cy
  have cx := (tendsto_const_nhds (x:=(1:ℝ))).sub xx
  have lx := (Real.continuousAt_log x0.ne').tendsto.comp xx
  have lx' := (Real.continuousAt_log (sub_pos.mpr x1).ne').tendsto.comp cx
  have L := (((ay.add ay').sub (yy.mul lx)).sub (cy.mul lx'))
  rw [bern_expand x0 x1 y0 y1]
  apply L.congr'
  filter_upwards [xx.eventually (Ioo_mem_nhds x0 x1),bounds] with i hi hY
  change Y i*Real.log (Y i)+(1-Y i)*Real.log (1-Y i)-Y i*Real.log (X i)-
    (1-Y i)*Real.log (1-X i)=bernPrice (Y i) (X i)
  exact (bern_expand hi.1 hi.2 hY.1 hY.2).symm

open scoped Classical in
theorem bern_zero_eventual {ι : Type*} {F : Filter ι} {y : ℝ} {X Y : ι → ℝ}
    (xx : Tendsto X F (𝓝 0)) (yy : Tendsto Y F (𝓝 y)) (yp : 0 < y)
    (bounds : ∀ᶠ i in F, Y i ∈ Icc 0 1) (L : ℝ) (Lp : 0 < L) :
    ∀ᶠ i in F,0<X i→L<bernPrice (Y i) (X i) := by
  let c := (L+2)/(y/2)
  have cp : 0<c := by dsimp [c];positivity
  have cl : Real.exp (-c)<1 := by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [xx.eventually (Iio_mem_nhds (Real.exp_pos (-c))),
    yy.eventually (Ioi_mem_nhds (show y/2<y by linarith)),bounds] with i hi hy hY hx0
  have x1 : X i<1 := hi.trans cl
  have xl : Real.log (X i) < -c := (Real.log_lt_log hx0 hi).trans_eq (Real.log_exp _)
  have A := Real.self_sub_one_le_mul_log hY.1
  have B := Real.self_sub_one_le_mul_log (sub_nonneg.mpr hY.2)
  have C : 0≤-(1-Y i)*Real.log (1-X i) := by
    rw [neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hY.2)
      (Real.log_nonpos (sub_nonneg.mpr x1.le) (sub_le_self _ hx0.le)))
  have H : L+2< -(Y i*Real.log (X i)) := by
    have b := mul_lt_mul_of_pos_left (neg_lt_neg xl) (show 0<y/2 by positivity)
    have d := mul_le_mul_of_nonneg_right hy.le (show 0≤-Real.log (X i) by linarith)
    have eq : (y/2)*c=L+2 := by dsimp [c];field_simp
    rw [neg_neg,eq] at b
    nlinarith only [b,d]
  rw [bern_expand hx0 x1 hY.1 hY.2]
  linarith

open scoped Classical in
/-- A frequently satisfied finite bound forces positive limiting
early mass when the late mass is strictly greater. It also retains
the exact weighted Bernoulli price, including late mass one. -/
theorem bern_budget_pass {ι : Type*} {F : Filter ι} [F.NeBot] {R X Y : ι → ℝ} {r x y B : ℝ}
    (rr : Tendsto R F (𝓝 r)) (xx : Tendsto X F (𝓝 x)) (yy : Tendsto Y F (𝓝 y))
    (rp : 0 < r) (inc : x < y)
    (bounds : ∀ᶠ i in F, X i ∈ Icc 0 1 ∧ Y i ∈ Icc 0 1)
    (cost : ∃ᶠ i in F, 0 < X i ∧ R i * bernPrice (Y i) (X i) ≤ B) :
    0<x ∧ r*bernPrice y x≤B := by
  have bx : x∈Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto xx (bounds.mono (fun _ h=>h.1))
  have by' : y∈Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto yy (bounds.mono (fun _ h=>h.2))
  have px : 0<x := by
    by_contra! no
    have z : x=0 := le_antisymm no bx.1
    subst x
    let L := max B 0/(r/2)+1
    have Lp : 0<L := by dsimp [L];positivity
    have Lr : B<(r/2)*L := by
      have p : r/2≠0 := by positivity
      have vl : (r/2)*L=max B 0+r/2 := by dsimp [L];field_simp
      rw [vl]
      linarith only [le_max_left B 0,rp]
    have pf := bern_zero_eventual xx yy inc (bounds.mono (fun _ h=>h.2)) L Lp
    have rE := rr.eventually (Ioi_mem_nhds (show r/2<r by linarith))
    obtain ⟨i,hh,u,v⟩:=(cost.and_eventually (pf.and rE)).exists
    have e := mul_lt_mul_of_pos_left (u hh.1) (show 0<r/2 by positivity)
    have p := mul_le_mul_of_nonneg_right v.le (Lp.trans (u hh.1)).le
    exact (Lr.trans (e.trans_le p)).not_ge hh.2
  refine ⟨px,?_⟩
  have lim := rr.mul (bern_tendsto_positive xx yy px (inc.trans_le by'.2) by'.1 by'.2
    (bounds.mono (fun _ h=>h.2)))
  by_contra! no
  obtain ⟨i,hb,e⟩:=(cost.and_eventually (lim.eventually (Ioi_mem_nhds no))).exists
  exact e.not_ge hb.2

end
end U12B220
