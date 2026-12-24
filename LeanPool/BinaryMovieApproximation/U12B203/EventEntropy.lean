/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B197.RestrictProject

/-! Convert the exact unnormalized logarithmic price to an event
partition, and compare to the original Bernoulli price without
pretending the geometric midpoint measure has total mass one. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory Filter InformationTheory U12B197
open scoped ENNReal
noncomputable section





/-- Single-atom term `p log (p/q)` in the relative-entropy cost. -/
def atomPrice (p q : ℝ) := p*Real.log (p/q)

/-- Sum the atom costs for a Boolean event and its complement. -/
def bernPrice (p q : ℝ) := atomPrice p q+atomPrice (1-p) (1-q)

theorem unit_log_price (μ ν : Measure Unit) [IsFiniteMeasure ν]
    (ac : μ ≪ ν) : logEntropy μ ν=atomPrice (μ univ).toReal (ν univ).toReal := by
  have L : llr μ ν=(fun _=>llr μ ν ()) := by funext x; cases x; rfl
  rw [logEntropy,L,integral_const,measureReal_def,smul_eq_mul,atomPrice]
  by_cases zero : ν univ=0
  · have dz : μ univ=0 := ac zero
    simp [dz]
  · have M := congrArg (fun M : Measure Unit=>M univ) (Measure.withDensity_rnDeriv_eq μ ν ac)
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at M
    have e : μ.rnDeriv ν=(fun _=>μ.rnDeriv ν ()) := by funext x;cases x;rfl
    rw [e,lintegral_const] at M
    have R := congrArg ENNReal.toReal M
    rw [ENNReal.toReal_mul] at R
    have p : 0<(ν univ).toReal := ENNReal.toReal_pos zero (measure_ne_top _ _)
    have E : (μ.rnDeriv ν ()).toReal=(μ univ).toReal/(ν univ).toReal := (eq_div_iff p.ne').mpr R
    rw [llr,E]

variable {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem event_atom_lower (ok : finiteLLR μ ν) {E : Set Y} (mE : MeasurableSet E) :
    atomPrice (μ E).toReal (ν E).toReal≤logEntropy (μ.restrict E) (ν.restrict E) := by
  let f : Y→Unit := fun _=>()
  have m : Measurable f := measurable_const
  have h := log_entropy_map m (restricted_finite mE ok)
  have u := unit_log_price ((μ.restrict E).map f) ((ν.restrict E).map f) h.1.1
  rw [Measure.map_apply m MeasurableSet.univ,Measure.map_apply m MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at u
  exact u.ge.trans h.2

theorem partition_atom_lower (ok : finiteLLR μ ν) {E : Set Y} (mE : MeasurableSet E) :
    atomPrice (μ E).toReal (ν E).toReal+
      atomPrice (μ Eᶜ).toReal (ν Eᶜ).toReal≤logEntropy μ ν := by
  rw [←d0_restrict_add_compl mE ok]
  exact add_le_add (event_atom_lower ok mE) (event_atom_lower ok mE.compl)

theorem atom_price_nonnegative_shift {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p-q≤atomPrice p q := by
  have L := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at L
  have Z := mul_le_mul_of_nonneg_left L hp.le
  have R : p*(q/p-1)=q-p := by field_simp [hp.ne']
  rw [R] at Z
  rw [atomPrice,Real.log_div hp.ne' hq.ne']
  linarith

theorem bern_price_nonneg {p q : ℝ} (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) :
    0≤bernPrice p q := by
  have a := atom_price_nonnegative_shift p0 q0
  have b := atom_price_nonnegative_shift (sub_pos.mpr p1) (sub_pos.mpr q1)
  unfold bernPrice
  linarith

/-- For a populated later bin, increasing the reference success
probability toward the true success probability only decreases
the Bernoulli relative entropy. Includes the y=1 endpoint. -/
theorem bern_price_decreases {q x y : ℝ} (q0 : 0 < q) (qx : q ≤ x) (xy : x ≤ y)
    (x1 : x < 1) (y1 : y ≤ 1) : bernPrice y x≤bernPrice y q := by
  have x0 := q0.trans_le qx
  have y0 := x0.trans_le xy
  have q1 := qx.trans_lt x1
  by_cases eq : y=1
  · simp only [eq,bernPrice,atomPrice,sub_self,zero_mul,one_mul,add_zero]
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le q0 qx)
  · have ylt : y<1 := lt_of_le_of_ne y1 eq
    have U : 0≤Real.log (x/q) := Real.log_nonneg ((one_le_div q0).mpr qx)
    have V : Real.log ((1-x)/(1-q))≤0 := Real.log_nonpos (by positivity)
      ((div_le_one (sub_pos.mpr q1)).mpr (sub_le_sub_left qx 1))
    have u := mul_le_mul_of_nonneg_right xy U
    have v := mul_le_mul_of_nonpos_right (sub_le_sub_left xy 1) V
    have N := bern_price_nonneg x0 x1 q0 q1
    unfold bernPrice atomPrice at N ⊢
    simp only [Real.log_div x0.ne' q0.ne',
      Real.log_div (sub_pos.mpr x1).ne' (sub_pos.mpr q1).ne'] at u v N
    simp only [Real.log_div y0.ne' x0.ne',Real.log_div y0.ne' q0.ne',
      Real.log_div (sub_pos.mpr ylt).ne' (sub_pos.mpr x1).ne',
      Real.log_div (sub_pos.mpr ylt).ne' (sub_pos.mpr q1).ne']
    linarith

theorem atom_price_denominator {p q u : ℝ} (p0 : 0 ≤ p) (qp : 0 < p → 0 < q)
    (qu : q ≤ u) : atomPrice p u≤atomPrice p q := by
  rcases p0.eq_or_lt with z|h
  · simp [atomPrice,←z]
  · have q0 := qp h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h (q0.trans_le qu))
      (div_le_div_of_nonneg_left p0 q0 qu)) p0

theorem bernoulli_event_bound (ok : finiteLLR μ ν) (m1 : μ univ = 1) (n1 : ν univ ≤ 1)
    {E : Set Y} (mE : MeasurableSet E) {x : ℝ}
    (qx : (ν E).toReal ≤ x) (xy : x < (μ E).toReal) :
    0<x ∧ bernPrice (μ E).toReal x≤logEntropy μ ν := by
  let y := (μ E).toReal
  let q := (ν E).toReal
  let v := (ν Eᶜ).toReal
  have yl : y+(μ Eᶜ).toReal=1 := by
    have u := congrArg ENNReal.toReal (measure_add_measure_compl (μ:=μ) mE)
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),m1,ENNReal.toReal_one] at u
  have qv : q+v≤1 := by
    have u := congrArg ENNReal.toReal (measure_add_measure_compl (μ:=ν) mE)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at u
    exact u.le.trans (by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠∞) n1)
  have y1 : y≤1 := by linarith [ENNReal.toReal_nonneg (a:=μ Eᶜ)]
  have yc : (μ Eᶜ).toReal=1-y := by linarith
  have yp : 0<y := (ENNReal.toReal_nonneg.trans qx).trans_lt xy
  have q0 : 0<q := ENNReal.toReal_pos (fun h=>yp.ne' (by simp [y,ok.1 h])) (measure_ne_top _ _)
  have v0 (p : 0<1-y) : 0<v := ENNReal.toReal_pos
    (fun h=>p.ne' (by rw [←yc,ok.1 h];simp)) (measure_ne_top _ _)
  have f := atom_price_denominator (sub_nonneg.mpr y1) v0 (show v≤1-q by linarith)
  have g := partition_atom_lower ok mE
  rw [yc] at g
  change atomPrice y q+atomPrice (1-y) v≤_ at g
  have H : bernPrice y q≤logEntropy μ ν := by
    unfold bernPrice
    exact (add_le_add le_rfl f).trans g
  exact ⟨q0.trans_le qx,(bern_price_decreases q0 qx xy.le (xy.trans_le y1) y1).trans H⟩

end
end U12B203
