/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierDiagonalInduction

/-! # Linear flows on the torus -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTorusLine
open MeasureTheory UnitAddTorus FourierHitCover FourierGlobalDefect FourierDiagonalInduction
open scoped BigOperators ComplexConjugate ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

/-- The point at time `t` of the linear flow with velocity `v` on the unit torus. -/
def line (v : d → ℝ) (t : ℝ) : UnitAddTorus d := fun i => (t*v i:UnitAddCircle)

/-- The pairing `∑ i, n i * v i` of an integer vector with the velocity `v`. -/
def frequency (v : d → ℝ) (n : d → ℤ) : ℝ := ∑ i, (n i:ℝ)*v i

omit [Fintype d] in
theorem line_add (v : d → ℝ) (s t : ℝ) : line v (s+t)=line v s+line v t := by
  funext i
  simp only [line,add_mul,AddCircle.coe_add,Pi.add_apply]

omit [Fintype d] in
theorem line_zero (v : d → ℝ) : line v 0=0 := by
  funext i
  simp [line]

omit [Fintype d] in
theorem line_neg (v : d → ℝ) (t : ℝ) : line v (-t)= -line v t := by
  funext i
  simp [line,neg_mul]

theorem line_fourier (v : d → ℝ) (n : d → ℤ) (t : ℝ) :
    mFourier n (line v t)=phaseExp (2*Real.pi*t*frequency v n) := by
  unfold mFourier line phaseExp frequency
  simp only [ContinuousMap.coe_mk,AddCircle.fourier_coe_apply]
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  simp only [div_one]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The frequency map has no nontrivial kernel for a dense test direction. -/
def IndependentDirection (v : d → ℝ) : Prop := ∀ n : d→ℤ, frequency v n=0→n=0

theorem independent_frequency_injective (v : d → ℝ) (hv : IndependentDirection v) :
    Function.Injective (frequency v) := by
  intro n m h
  have hz : frequency v (n-m)=0 := by
    unfold frequency at *
    simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    linarith only [h]
  exact sub_eq_zero.mp (hv _ hz)

theorem line_infDist_invariant (v : d → ℝ) (x : UnitAddTorus d) (t : ℝ) :
    Metric.infDist (x+line v t) (Set.range (line v))=Metric.infDist x (Set.range (line v)) := by
  have hne := Set.range_nonempty (line v)
  apply le_antisymm
  · apply (Metric.le_infDist hne).2
    rintro _ ⟨s,rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x:=x+line v t) (Set.mem_range_self (f:=line v) (s+t))
    rw [line_add,dist_add_right] at h
    exact h
  · apply (Metric.le_infDist hne).2
    rintro _ ⟨s,rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x:=x) (Set.mem_range_self (f:=line v) (s-t))
    have he : line v (s-t)+line v t=line v s := by rw [←line_add,sub_add_cancel]
    rw [←dist_add_right x (line v (s-t)) (line v t),he] at h
    exact h

/-- The distance from a torus point to the range of the line with velocity `v`, as a complex
continuous function. -/
def distToLine (v : d → ℝ) : C(UnitAddTorus d,ℂ) :=
  ⟨fun x=>Metric.infDist x (Set.range (line v)),Complex.continuous_ofReal.comp
    (Metric.continuous_infDist_pt _)⟩

theorem distToLine_invariant (v : d → ℝ) (x : UnitAddTorus d) (t : ℝ) :
    distToLine v (x+line v t)=distToLine v x := by simp [distToLine,line_infDist_invariant]

theorem exists_phase_minus_one (v : d → ℝ) (hv : IndependentDirection v) (n : d → ℤ) (hn : n ≠ 0) :
    ∃ t:ℝ,mFourier n (line v t)= -1 := by
  have hν : frequency v n≠0 := fun h=>hn (hv n h)
  refine ⟨1/(2*frequency v n),?_⟩
  rw [line_fourier]
  have he : 2*Real.pi*(1/(2*frequency v n))*frequency v n=Real.pi := by field_simp
  rw [he]
  unfold phaseExp
  exact Complex.exp_pi_mul_I

theorem invariant_coeff_zero (v : d → ℝ) (hv : IndependentDirection v) (f : C(UnitAddTorus d, ℂ))
    (hinv : ∀ x t, f (x + line v t) = f x) (n : d → ℤ) (hn : n ≠ 0) :
    mFourierCoeff f n=0 := by
  obtain ⟨t,ht⟩ := exists_phase_minus_one v hv (-n) (neg_ne_zero.mpr hn)
  have hh := integral_add_right_eq_self (μ:=(volume : Measure (UnitAddTorus d)))
    (fun x : UnitAddTorus d=>mFourier (-n) x • f x) (line v t)
  have he : (fun x : UnitAddTorus d=>mFourier (-n) (x+line v t) • f (x+line v t)) =
      fun x=> - (mFourier (-n) x • f x) := by
    funext x
    have hmul : mFourier (-n) (x+line v t)=mFourier (-n) x*mFourier (-n) (line v t) := by
      unfold mFourier
      simp only [ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,zsmul_add,
        AddCircle.toCircle_add,
          Circle.coe_mul,←Finset.prod_mul_distrib]
    rw [hmul,ht,hinv]
    simp
  rw [he,integral_neg] at hh
  unfold mFourierCoeff
  exact (neg_eq_self.mp hh)

theorem constant_of_line_invariant (v : d → ℝ) (hv : IndependentDirection v)
    (f : C(UnitAddTorus d, ℂ))
    (hinv : ∀ x t, f (x + line v t) = f x) : ∀ x,f x=f 0 := by
  classical
  have hz (n:d→ℤ) (hn:n≠0) : mFourierCoeff f n=0 := invariant_coeff_zero v hv f hinv n hn
  have hsum : Summable (mFourierCoeff f) :=
    summable_of_ne_finset_zero (s:={0}) (fun n hn=>hz n (by simpa using hn))
  have hconst (x:UnitAddTorus d) : f x=mFourierCoeff f 0 := by
    have hh := (hasSum_mFourier_series_apply_of_summable (f:=f) hsum x).tsum_eq.symm
    rw [tsum_eq_single (0:d→ℤ)] at hh
    · simpa [mFourier_zero] using hh
    · intro n hn
      simp [hz n hn]
  intro x
  rw [hconst x,hconst 0]

/-- Kronecker dense-line theorem in finite-dimensional unit tori, proved
by the actual Haar character coefficients and the distance to the orbit.
No general Pontryagin duality premise. -/
theorem denseRange_line (v : d → ℝ) (hv : IndependentDirection v) :
    DenseRange (line v) := by
  intro x
  apply (Metric.mem_closure_iff_infDist_zero (Set.range_nonempty (line v))).2
  have hh := constant_of_line_invariant v hv (distToLine v) (distToLine_invariant v) x
  have hzero : Metric.infDist (0:UnitAddTorus d) (Set.range (line v))=0 :=
    Metric.infDist_zero_of_mem ⟨0,line_zero v⟩
  change ((Metric.infDist x (Set.range (line v)):ℝ):ℂ)=
    ((Metric.infDist 0 (Set.range (line v)):ℝ):ℂ) at hh
  rw [hzero,Complex.ofReal_zero] at hh
  exact Complex.ofReal_eq_zero.mp hh

/-- A concrete independent direction from the classical Liouville number. -/
def finiteDirection (r : ℕ) : Fin r→ℝ := fun i=>(liouvilleNumber 2)^i.val

theorem finiteDirection_independent (r : ℕ) : IndependentDirection (finiteDirection r) := by
  intro n hn
  let P : Polynomial ℤ := ∑ i:Fin r, Polynomial.monomial i.val (n i)
  have hP : Polynomial.aeval (liouvilleNumber 2) P=0 := by
    unfold P
    simp only [map_sum,Polynomial.aeval_monomial,algebraMap_int_eq]
    exact hn
  have hz : P=0 := (transcendental_iff.mp (transcendental_liouvilleNumber (m:=2) (by norm_num))) P
      hP
  funext i
  have hh := congrArg (fun Q:Polynomial ℤ=>Q.coeff i.val) hz
  have he : P.coeff i.val=n i := by
    unfold P
    rw [←Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hji
      exact Polynomial.coeff_monomial_of_ne _ (fun eq=>hji (Fin.ext eq.symm))
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [he,Polynomial.coeff_zero] at hh
  exact hh

theorem finiteDirection_dense (r : ℕ) : DenseRange (line (finiteDirection r)) :=
  denseRange_line (finiteDirection r) (finiteDirection_independent r)

end FourierTorusLine

end
end FourierBank
