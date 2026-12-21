/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzeNativeWords

/-! Supports the binary-movie formalization, beginning with `spanBand`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

/-- Duration band with allowed interval `(l,r]` and cap `r`. -/
def spanBand (l r : ℝ) : Band:=(r,Ioc l r)
/-- Word of `k` alternating short and long exterior duration tests. -/
def flankWord (u v z : ℝ) : ℕ→List Band
  | 0 => []
  | k+1 => spanBand 0 z::spanBand u v::flankWord u v z k
theorem flank_valid {u v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (k : ℕ) : validWord
    (flankWord u v z k) := by
  induction k with
  | zero => simp [validWord,flankWord]
  | succ k ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hz, measurableSet_Ioc⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hv, measurableSet_Ioc⟩
      · exact ih _ h
theorem flank_budget (u v z : ℝ) (k : ℕ) : budget (flankWord u v z k)=(k:ℝ)*(z+v) := by
  induction k with
  | zero => simp [flankWord,budget]
  | succ k ih =>
    change z+(v+budget (flankWord u v z k))=_
    rw [ih];push_cast;ring
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
omit [Fintype X] [DecidableEq X] in
theorem region_zero : region b false=opp b := by funext j;cases h:b j <;> simp [region,opp,h]
omit [Fintype X] [DecidableEq X] in
theorem region_one : region b true=b := by funext j;cases h:b j <;> simp [region,h]
theorem escape_weight (d : X → Bool) (w : X → ℝ) (x : Inside d) (s : ℝ) (hs : 0 ≤ s) (nn : ∀ j,
    0 ≤ w j) :
    (∑ e,ENNReal.ofReal (escapeK C d s x e)*ENNReal.ofReal
      (w e))=ENNReal.ofReal (exitD C d w s x) := by
  rw [escape_pay,ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (escape_nn C d hs x e) (nn e))]
  exact Finset.sum_congr rfl (fun e _ => (ENNReal.ofReal_mul (escape_nn C d hs x e)).symm)
theorem word_visit (y : Bool) (l r : ℝ) (hl : 0 ≤ l) (lr : l ≤ r) (ls : List Band) (w : X → ℝ)
    (nn : ∀ e, 0 ≤ w e) (tail : ∀ e, wordMass C b (!y) ls e = ENNReal.ofReal (w e)) (i : X) :
    wordMass C b y (spanBand l r :: ls) i = ENNReal.ofReal (visit C (region b y) l r w i) := by
  classical
  let d := region b y
  by_cases h : region b y i = true
  · let x : Inside d := ⟨i, h⟩
    simp only [wordMass, spanBand, tail, visit, dite_eq_left h]
    trans
      ∫⁻ t in Ioc 0 r,
        (Ioc l r).indicator
          (fun s => ∑ e, ENNReal.ofReal (escapeK C d s x e) * ENNReal.ofReal (w e)) t
    · apply setLIntegral_congr_fun measurableSet_Ioc; intro t _;
      by_cases hh : t ∈ Ioc l r <;> simp [hh, d, x]
    rw [lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hl),
      intervalIntegral.integral_of_le lr,
      ofReal_integral_eq_lintegral_ofReal ((exitD_cont C d w x).intervalIntegrable ..).1]
    · apply setLIntegral_congr_fun measurableSet_Ioc; intro s hs;
      exact escape_weight C d w x s (hl.trans hs.1.le) nn
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l r) measurableSet_Ioc] with s
        hs
      rw [exitD_pay]; apply Finset.sum_nonneg; intro j _;
      apply mul_nonneg (killed_kernel_nonneg _ (hl.trans hs.1.le) ..)
      exact
        Finset.sum_nonneg fun e _ =>
          mul_nonneg
            (by
              split <;>
                first
                | exact le_rfl
                | exact C.nonneg ..)
            (nn e)
  · simp [wordMass, visit, h]
theorem word_clock (y : Bool) (U : ℝ) (E : Set ℝ) (me : MeasurableSet E) (ls : List Band) (x :
    Inside (region b y))
    (w : X → ℝ) (nn : ∀ e, 0 ≤ w e) (tail : ∀ e, wordMass C b (!y) ls e = ENNReal.ofReal (w e)) :
    wordMass C b y ((U,E)::ls) x=clockSlice U (fun t => exitD C (region b y) w t x) E := by
  classical
  simp only [wordMass,x.property,dite_true,tail,clockSlice,withDensity_apply _ me]
  rw [show (volume.restrict (Icc 0 U):Measure ℝ)=volume.restrict (Ioc 0 U) from
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm,←lintegral_indicator me]
  apply setLIntegral_congr_fun measurableSet_Ioc;intro s hs;by_cases h : s∈E
  · simpa [h] using escape_weight C _ w x s hs.1.le nn
  · simp [h]
theorem flank_value {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (k : ℕ) (i : X) :
    wordMass C b true (flankWord u v z k) i=ENNReal.ofReal (farGate C b u v z k i) := by
  induction k generalizing i with
  | zero => simp [flankWord,wordMass,farGate]
  | succ k ih =>
    have a (e : X) := word_visit C b false u v hu hv (flankWord u v z k) (farGate C b u v z k) (fun
      e => (far_bounds C b hu hv hz k e).1) ih e
    simp only [region_zero] at a
    have b' := word_visit C b true 0 z le_rfl hz (spanBand u v::flankWord u v z k) (nearGate C b u v
      z k)
      (fun e => (near_bounds C b hu hv hz k e).1) a i
    simpa [region_one,flankWord,farGate,nearGate] using b'
theorem central_value {u v z l r : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (hl : 0 ≤ l) (hr : l ≤
    r)
    (k : ℕ) (i : X) :
    wordMass C b true (spanBand l r::spanBand u v::flankWord u v z k) i=
      ENNReal.ofReal (visit C b l r (nearGate C b u v z k) i) := by
  have a (e : X):=word_visit C b false u v hu hv _ (farGate C b u v z k) (fun e =>
    (far_bounds C b hu hv hz k e).1) (flank_value C b hu hv hz k) e
  simp only [region_zero] at a
  simpa [region_one] using word_visit C b true l r hl hr _ (nearGate C b u v z k) (fun e =>
    (near_bounds C b hu hv hz k e).1) a i

end A62U12.Ideal
