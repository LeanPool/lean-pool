/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B143.ClockMesh
public import LeanPool.BinaryMovieApproximation.U12B139.NativePlayback
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Bounds on the supremum of the literal Poisson clock over the whole
interval, obtained first on finite tests and then by continuity from below. -/

@[expose] public section
namespace U12B143
noncomputable section


open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
/-- Index for the clock supremum: either endpoint or an in-window rational probe. -/
abbrev ClockIndex (T : ℝ) := Option (Option {q : ℚ // (q:ℝ)∈Icc 0 T})

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
/-- Evaluate an endpoint-or-rational clock index inside the observation window. -/
def clockSample {T : ℝ} (T0 : 0 ≤ T) : ClockIndex T→Icc 0 T
  | none=>⟨0,le_rfl,T0⟩
  | some none=>⟨T,T0,le_rfl⟩
  | some (some q)=>⟨(q.val:ℝ),q.property⟩

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
theorem clockSup_witness {T h x : ℝ} (T0 : 0 ≤ T) (x0 : 0 ≤ x) (ω : Epochs)
    (e : ENNReal.ofReal x < clockSup T h ω) :
    ∃ i : ClockIndex T,x< |motion T h (clockSample T0 i) ω| := by
  unfold clockSup at e
  rw [lt_sup_iff,lt_sup_iff,lt_iSup_iff] at e
  rcases e with (l|r)|⟨q,qx⟩
  · exact ⟨none,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg x0).mp l⟩
  · exact ⟨some none,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg x0).mp r⟩
  · by_cases hq : (q:ℝ)∈Icc 0 T
    · rw [ite_eq_left hq] at qx
      exact ⟨some (some ⟨q,hq⟩),(ENNReal.ofReal_lt_ofReal_iff_of_nonneg x0).mp qx⟩
    · rw [ite_eq_right hq] at qx
      exact (not_lt_of_ge bot_le qx).elim

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
theorem clockSup_tail_mul {T h x : ℝ} (T0 : 0 < T) (hh : 0 < h) (x0 : 0 ≤ x) :
    ENNReal.ofReal (x^2)*(epochLaw (T/h).toNNReal) {ω | x<(clockSup T h ω).toReal}≤
      ENNReal.ofReal (T*h) := by
  let μ := epochLaw (T/h).toNNReal
  obtain ⟨enumerate,onto⟩ := exists_surjective_nat (ClockIndex T)
  let s (j : ℕ) := clockSample T0.le (enumerate j)
  let A (n : ℕ) : Set Epochs := {ω | ∃ j<n,x≤|motion T h (s j) ω|}
  have am : Monotone A := by
    intro n m nm ω h
    obtain ⟨j,jl,e⟩ := h
    exact ⟨j,jl.trans_le nm,e⟩
  have bound (n : ℕ) : ENNReal.ofReal (x^2)*μ (A n)≤ENNReal.ofReal (T*h) := by
    let I := (Finset.range n).image s
    let O := I.orderIsoOfFin rfl
    let b (i : Fin I.card) : Icc 0 T := O i
    have mono : Monotone b := fun _ _ e=>O.monotone e
    let a := closedPartition T0.le b mono
    have subset : A n⊆{ω | ∃ i, x≤|motion T h (a.time i) ω|} := by
      intro ω w
      obtain ⟨j,hj,h⟩ := w
      have mj : s j∈I := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
      let i : Fin I.card := O.symm ⟨s j,mj⟩
      have eq : a.time i.castSucc.succ=(s j:ℝ) :=
        (closedPartition_mid T0.le b mono i).trans
          (congrArg (fun t : I=>((t.val:Icc 0 T):ℝ)) (O.apply_symm_apply ⟨s j,mj⟩))
      exact ⟨i.castSucc.succ,eq.symm ▸ h⟩
    exact (mul_le_mul_right (measure_mono subset) _).trans (partition_max_bound a T0 hh x0)
  have inside : {ω : Epochs | x<(clockSup T h ω).toReal}⊆⋃ n,A n := by
    intro ω w
    have finite : clockSup T h ω≠⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (clockSup_finite T0.le hh.le ω)
    have e : ENNReal.ofReal x<clockSup T h ω := by
      rw [←ENNReal.ofReal_toReal finite]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg x0).mpr w
    obtain ⟨i,hi⟩ := clockSup_witness T0.le x0 ω e
    obtain ⟨n,rfl⟩ := onto i
    exact mem_iUnion.mpr ⟨n+1,n,Nat.lt_succ_self n,hi.le⟩
  apply (mul_le_mul_right (measure_mono inside) _).trans
  rw [am.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le bound

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
/-- Maximal tail of the actual centered clock, uniformly in its whole
continuum observation interval. -/
theorem clockSup_tail {T h x : ℝ} (T0 : 0 < T) (hh : 0 < h) (x0 : 0 < x) :
    (epochLaw (T/h).toNNReal) {ω | x<(clockSup T h ω).toReal} ≤
      ENNReal.ofReal (T*h/x^2) := by
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos x0)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl _) (Or.inl ENNReal.ofReal_ne_top)).mpr
  · rw [mul_comm]
    exact clockSup_tail_mul T0 hh x0.le
  · exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos x0)).ne'

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
theorem inv_square_integral (a v : ℝ) (a0 : 0 < a) (v0 : 0 ≤ v) :
    (∫⁻ t in Ioi a,ENNReal.ofReal (v/t^2))=ENNReal.ofReal (v/a) := by
  have e (t : ℝ) (ht : t∈Ioi a) : v/t^2=v*t^(-2:ℝ) := by
    rw [div_eq_mul_inv,show (-2:ℝ) = -(2:ℝ) by norm_num,
      Real.rpow_neg (a0.trans ht).le,Real.rpow_two]
  have F : IntegrableOn (fun t : ℝ=>v*t^(-2:ℝ)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) a0).const_mul v
  have g := ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioi (a:=a))
  rw [lintegral_congr_ae (g.mono (fun t ht=>congrArg ENNReal.ofReal (e t ht)))]
  rw [←ofReal_integral_eq_lintegral_ofReal F
    (g.mono (fun t ht=>mul_nonneg v0 (Real.rpow_nonneg (a0.trans ht).le _)))]
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) a0]
  congr 1
  norm_num [show (-2:ℝ)+1=-(1:ℝ) by norm_num,Real.rpow_neg a0.le]
  ring

open Classical Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal U12B136 U12B139 in
open scoped NNReal ENNReal in
/-- Expected true maximum clock displacement: the exact square-root scale
and constant 2, on the measured count-plus-uniform epoch experiment. -/
theorem clockSup_mean {T h : ℝ} (T0 : 0 < T) (hh : 0 < h) :
    (∫⁻ ω,clockSup T h ω ∂epochLaw (T/h).toNNReal) ≤ ENNReal.ofReal (2*Real.sqrt (T*h)) := by
  let μ := epochLaw (T/h).toNNReal
  let D (ω : Epochs) := (clockSup T h ω).toReal
  let v := T*h
  let a := Real.sqrt v
  have v0 : 0<v := mul_pos T0 hh
  have a0 : 0<a := Real.sqrt_pos.mpr v0
  have sq : a^2=v := Real.sq_sqrt v0.le
  have eq (ω : Epochs) : ENNReal.ofReal (D ω)=clockSup T h ω := by
    apply ENNReal.ofReal_toReal
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (clockSup_finite T0.le hh.le ω)
  have mD : Measurable D := (clockSup_meas T h).ennreal_toReal
  simp_rw [←eq]
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (fun _=>ENNReal.toReal_nonneg)) mD.aemeasurable]
  have union : Ioi (0:ℝ)=Ioc 0 a∪Ioi a := by
    ext t
    simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Ioc]
    constructor
    · intro ht
      exact (le_or_gt t a).elim (fun x=>Or.inl ⟨ht,x⟩) Or.inr
    · rintro (l|r)
      · exact l.1
      · exact a0.trans r
  have disj : Disjoint (Ioc (0:ℝ) a) (Ioi a) :=
    Set.disjoint_left.mpr (fun _ l r=>not_lt_of_ge l.2 r)
  rw [union,lintegral_union measurableSet_Ioi disj]
  have l : (∫⁻ t in Ioc (0:ℝ) a, μ {ω | t<D ω})≤ENNReal.ofReal a := by
    calc
      _≤∫⁻ _t in Ioc (0:ℝ) a,(1:ℝ≥0∞) :=
        lintegral_mono (fun _=>prob_le_one)
      _=_ := by rw [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero]
  have r : (∫⁻ t in Ioi a, μ {ω | t<D ω})≤ENNReal.ofReal (v/a) := by
    rw [←inv_square_integral a v a0 v0.le]
    exact setLIntegral_mono' measurableSet_Ioi (fun t ht=>clockSup_tail T0 hh (a0.trans ht))
  apply (add_le_add l r).trans
  apply le_of_eq
  rw [←ENNReal.ofReal_add a0.le (div_nonneg v0.le a0.le),←sq]
  congr 1
  field_simp
  ring

end
end U12B143
