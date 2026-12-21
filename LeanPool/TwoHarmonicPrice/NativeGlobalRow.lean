/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeRowCovariance

/-! Compatibility across horizons, on the original probability space. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

open TopologicalSpace

theorem cross_total {X Y B : Proc Ω} (h : Cross F P X Y B) (x : X 0 =ᵐ[P] 0) (b : B 0 = 0)
    (t : ℝ≥0) : (∫ ω, X t ω * Y t ω - B t ω ∂P) = 0 := by
  have e := Martingale.setIntegral_eq h (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  rw [Measure.restrict_univ] at e
  refine e.symm.trans ?_
  rw [← integral_zero Ω ℝ (μ := P)]
  apply integral_congr_ae
  filter_upwards [x] with ω hw
  simp [hw, b]

theorem cross_same {I J B C D : Proc Ω} (p : Cross F P I I B) (q : Cross F P J J C)
    (r : Cross F P I J D) (i0 : I 0 =ᵐ[P] 0) (j0 : J 0 =ᵐ[P] 0) (b : B 0 = 0) (c : C 0 = 0)
    (d : D 0 = 0) {t : ℝ≥0} (e : B t = D t) (f : C t = D t) : I t =ᵐ[P] J t := by
  let Z := fun ω => (I t ω - J t ω) ^ 2
  let U := fun ω => I t ω * I t ω - B t ω
  let V := fun ω => J t ω * J t ω - C t ω
  let W := fun ω => I t ω * J t ω - D t ω
  have u : Integrable U P := Martingale.integrable p t
  have v : Integrable V P := Martingale.integrable q t
  have w : Integrable W P := Martingale.integrable r t
  have eq : Z = fun ω => U ω + V ω - 2 * W ω := by
    ext ω
    simp only [Z, U, V, W, e, f]
    ring
  have zi : Integrable Z P := by rw [eq]; exact (u.add v).sub (w.const_mul _)
  have ez : (∫ ω, Z ω ∂P) = 0 := by
    have uv : Integrable (fun ω => U ω + V ω) P := u.add v
    rw [eq, integral_sub uv (w.const_mul 2), integral_add u v, integral_const_mul]
    have a₁ : (∫ ω, U ω ∂P) = 0 := cross_total p i0 b t
    have a₂ : (∫ ω, V ω ∂P) = 0 := cross_total q j0 c t
    have a₃ : (∫ ω, W ω ∂P) = 0 := cross_total r i0 d t
    rw [a₁, a₂, a₃]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) zi).mp ez] with ω h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem cut_area_zero (a : Proc Ω) (R : ℝ≥0) : cut R (area a) 0 = 0 := by
  ext ω
  simp [cut, area]

variable [Fintype ι] {X : ι → Proc Ω} {a : Cov Ω ι} {H G : Field Ω ι} {I Y : Proc Ω}
  {T R : ℝ≥0}

theorem Row.agree (u : Row F P T H X I) (v : Row F P R H X Y) (x : VectorMG F P X a)
    (h : Regular F H) {t : ℝ≥0} (ht : t ≤ T) (hr : t ≤ R) : I t =ᵐ[P] Y t := by
  refine
      cross_same (u.pair u x h h) (v.pair v x h h) (u.pair v x h h) u.zero v.zero
        (cut_area_zero _ _) (cut_area_zero _ _) (cut_area_zero _ _) ?_ ?_ <;>
    simp only [cut, min_eq_left (le_min ht ht), min_eq_left (le_min hr hr),
      min_eq_left (le_min hr ht)]

/-- Requires the stopped process to realize the stochastic row integral at every horizon. -/
def AllRows (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (H : Field Ω ι) (X : ι → Proc Ω)
    (I : Proc Ω) :=
  ∀ T, Row F P T H X (cut T I)

omit [IsFiniteMeasure P] in
theorem mg_of_cuts {Z : Proc Ω} (h : ∀ T, Martingale (cut T Z) F P) : Martingale Z F P := by
  refine ⟨fun r => ?_, fun s t st => ?_⟩
  · simpa only [cut, min_self] using (h r).stronglyMeasurable r
  · simpa only [cut, min_self, min_eq_left st] using (h t).condExp_ae_eq st

omit [IsFiniteMeasure P] in
theorem continuous_of_cuts {Z : Proc Ω}
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, Continuous (fun t => cut n Z t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
  filter_upwards [ae_all_iff.mpr h] with ω hh
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine (hh n).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact congrArg (fun r => Z r ω) (min_eq_left (le_of_lt hs))

theorem allRows_exists (x : VectorMG F P X a) (h : Regular F H) : ∃ I, AllRows F P H X I := by
  choose J hj using row_exists x h
  let I := fun t => J ⌈t⌉₊ t
  have i_m (t : ℝ≥0) : StronglyMeasurable[F t] (I t) := (hj _).mg.stronglyMeasurable t
  have agree (T r : ℝ≥0) : J T r =ᵐ[P] cut T I r :=
    ((hj T).stopped r).trans ((hj T).agree (hj _) x h (min_le_right _ _) (Nat.le_ceil _))
  have con (T : ℝ≥0) : ∀ᵐ ω ∂P, Continuous (fun t => cut T I t ω) := by
    have agree' (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, J T (min (min t T) n) ω = J n (min (min t T) n) ω := by
      let f := fun t : ℝ≥0 => min (min t T) n
      have fc : Continuous f := by unfold f; fun_prop
      have dd (k : ℕ) :=
        (hj T).agree (hj (n : ℝ≥0)) x h (t := f (denseSeq ℝ≥0 k))
          ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
      filter_upwards [(hj T).cont, (hj (n : ℝ≥0)).cont, ae_all_iff.mpr dd] with ω c d e
      have E := (denseRange_denseSeq ℝ≥0).equalizer (c.comp fc) (d.comp fc) (funext e)
      exact fun t => congrFun E t
    filter_upwards [(hj T).cont, ae_all_iff.mpr agree'] with ω c e
    refine (c.comp (continuous_id.min (continuous_const (y := T)))).congr ?_
    intro t
    simpa only [min_eq_left (Nat.le_ceil (min t T))] using! e ⌈min t T⌉₊ t
  refine ⟨I, fun T => ?_⟩
  have u := hj T
  have sq (t : ℝ≥0) := (u.sq t).ae_eq (agree T t)
  refine
    ⟨u.mg.congr (fun r => (i_m _).mono (F.mono (min_le_left r T))) (agree T), con T,
      (agree T 0).symm.trans u.zero, sq, u.gs, fun t => ?_⟩
  have eq : (sq t).toLp (cut T I t) = (u.sq t).toLp (J T t) :=
    Lp.ext ((sq t).coeFn_toLp.trans ((agree T t).symm.trans (u.sq t).coeFn_toLp.symm))
  rw [eq]
  exact u.approx t

end Bridge
end C201.AppendixB.Path
