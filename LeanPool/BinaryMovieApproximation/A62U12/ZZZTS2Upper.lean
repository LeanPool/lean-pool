/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZSWordRates

/-! Concrete S2 physical upper: no invariant register, target marginal,
per-family branch, work, entropy or depth premises. Scale constants depend
on the fixed stencil, horizon and location of the parity edge only. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Bridge A62U12.Mark A62U12.Window A62U12.Palm A62U12.Physical
  A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete measurable structure on the depth-indexed register. -/
local instance (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
/-- Common lower bound given by the smaller of a uniform word mass and one half. -/
def minMass (k : ℕ) := min (unif (Word k)) (1/2)
theorem minMass_pos (k : ℕ) : 0<minMass k := lt_min (unif_pos _) (by norm_num)
/-- Calibrated pair of duration-dependent emission designs: quantized words and parity pulses. -/
def s2 (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool) : Design (alphabet k b) (minMass k) :=
  match b with
  | false => {
    D := cuts (2^(k+1)),g := wordRow k,prob:=word_row_prob k,
    meas:=fun x => quant_meas _ (wordIndex k x),cells:=fun x => quant_cells _ (wordIndex k x),
    low:=fun x => (min_le_left _ _).trans_eq (word_calibration k x).symm}
  | true => {
    D := parityCuts c,g := parityRow c,prob:=parity_row_prob c,meas:=parity_row_meas c,
        cells:=parity_cells c,
    low:=fun x => (min_le_right _ _).trans_eq (show (1/2:ℝ)=target (parityRow c) x by
      rw [parity_calibration c hc x];norm_num [unif])}
theorem s2_cal (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool) (x : alphabet k b) :
    target (s2 k c hc b).g x=unif (alphabet k b) := by
  cases b
  · exact word_calibration k x
  · exact parity_calibration c hc x
theorem s2_slack (k : ℕ) : ∃ K : ℕ,3≤2^K ∧ d K≤(1/2:ℝ)*minMass k ∧ d K≤unif (Buffer k) := by
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (lt_min (mul_pos
    (by norm_num : 0<(1/2:ℝ)) (minMass_pos k)) (unif_pos (Buffer k))) (by norm_num : (1/2:ℝ)<1)
  have le := d_anti (by omega : n≤n+2)
  refine ⟨n+2,?_,le.trans ((lt_min_iff.mp h).1.le),le.trans ((lt_min_iff.mp h).2.le)⟩
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤n+2)
  exact (by norm_num : 3≤2^2).trans hl
theorem s2_physical_upper (k : ℕ) (c W : ℝ) (hc : Real.log (3 / 2) ≤ c) (hW : 0 ≤ W) :
    ∃ F : ℝ,∃ K : ℕ,1≤F ∧ ∀ ε : ℝ,0<ε → ε≤1 →
    ∃ J : ℕ,(2:ℝ)^J≤2*F/ε ∧
    let B := 2^(4*J)
    ∃ G : ∀ i,Guarantees B J ((s2 k c hc) i).D ((s2 k c hc) i).g (minMass k),
    let A := wordMachine k (s2 k c hc) J B (minMass_pos k) G (s2_cal k c hc)
    let f := idealVisit k (s2 k c hc)
    let q := timedRow k (s2 k c hc) J B (minMass_pos k) G (s2_cal k c hc)
    let T := appendPerm (2*k+1) (Word k)
    (∑ x,rho A x)=1 ∧ (∀ x,physical A x x=0) ∧
    (∀ x y,0<physical A x y ∨ ∃ z,0<physical A x z ∧ 0<physical A z y) ∧
    (∑ x,∑ y,flow A x y)≤(1+coeff k (s2 k c hc))*(2*F/ε) ∧
    entropy A≤(Real.log 2*coeff k (s2 k c hc)+3*((25+3*(K:ℝ))*Real.log 2))*(2*F/ε) ∧
    (∀ x,(∑ y,physical A x y)≤4*(2*F/ε)^2) ∧
    ∃ P Q : Measure (Icc 0 W→Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ∀ E,MeasurableSet E →
      P E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) f) (regDraw (fun x y => ENNReal.ofReal (old T x y)) f) W E ∧
      Q E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) q) (regDraw (fun x y => ENNReal.ofReal (A.reg x y)) q) W E ∧
      P E≤Q E+ENNReal.ofReal ε ∧ Q E≤P E+ENNReal.ofReal ε := by
  let u := s2 k c hc
  let a := minMass k
  have ha := minMass_pos k
  let C := max (markAccuracyConstant (u false).D) (markAccuracyConstant (u true).D)
  have cm (i : Bool) : markAccuracyConstant (u
    i).D≤C := by cases i <;> first | exact le_max_left _ _ | exact le_max_right _ _
  have cm0 : 0≤C := (show 0≤markAccuracyConstant
    (u false).D by unfold markAccuracyConstant;positivity).trans (cm false)
  let H := C*(1+2/a)/a
  have hH : 0≤H := div_nonneg (mul_nonneg cm0 (by have h : 0<a := ha;positivity)) ha.le
  let F := max 1 (max (2*C/a) (H+(H+2)*(2+4*W/a)))
  have f1 : 1≤F := le_max_left _ _
  have hr i : 2*markAccuracyConstant (u i).D/a≤F := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cm _) (by norm_num)) ha.le
  have hm i : markAccuracyConstant (u i).D*(1+2/a)/a≤H := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cm i) (by have h : 0<a := ha;positivity)) ha.le
  let K := (s2_slack k).choose
  have hK := (s2_slack k).choose_spec.1
  have km := (s2_slack k).choose_spec.2.1
  have kw := (s2_slack k).choose_spec.2.2
  refine ⟨F,K,f1,?_⟩;intro ε he h1
  obtain ⟨J,cost,G,pm,tr,en,movie⟩ := word_certificate k u ha hW hH hr hm
    ((le_max_right _ _).trans (le_max_right _ _)) he h1 (h1.trans f1) (s2_cal k c hc) K hK km kw
  have cn : 0≤coeff k u := by unfold coeff;apply Finset.sum_nonneg;intro i _;positivity
  let B := 2^(4*J)
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨J,cost,G,pm,no_micro_loop k u J B ha G (s2_cal k c hc),path_at_most_two k u J B ha G
    (s2_cal k c hc),?_,?_,?_,movie⟩
  · rw [mean_genuine]
    have o : (1:ℝ)≤2^J := one_le_pow₀ (by norm_num)
    calc
      _ ≤ coeff k u*(2:ℝ)^J+2^J := add_le_add tr o
      _ = (1+coeff k u)*2^J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cost (by linarith)
  · exact en.trans (mul_le_mul_of_nonneg_left cost
    (by have l : 0≤Real.log 2 := Real.log_nonneg (by norm_num);positivity))
  · intro x;rw [exact_escape k u J B ha G (s2_cal k c hc) hB]
    have p : (4:ℝ)^x.1.2.val≤4^J := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ];apply le_trans (mul_le_mul_of_nonneg_right p (by norm_num))
    have e : (4:ℝ)^J=(2^J:ℝ)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    rw [e,mul_comm];
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cost 2) (by norm_num)
end A62U12.Family
