/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeRowProduct

/-! Joint brackets of integral rows on different deterministic horizons. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable [Fintype ι] {X : ι → Proc Ω} {a : Cov Ω ι} {H G : Field Ω ι} {I Y : Proc Ω}
  {T R : ℝ≥0}

/-- Contracts a process row against the first index of the covariance matrix. -/
def contract (a : Cov Ω ι) (H : Field Ω ι) : Field Ω ι := fun t ω j =>
  ∑ i, H t ω i * a t ω i j

omit [IsFiniteMeasure P] in
theorem Row.stopped (u : Row F P T H X I) (t : ℝ≥0) : I t =ᵐ[P] I (min t T) := by
  have e (r : ℝ≥0) : TendstoInMeasure P (fun n => grid T H X n r) atTop (I r) :=
    (tendstoInMeasure_of_tendsto_Lp (u.approx r)).congr (fun n => (u.gs n r).coeFn_toLp)
      (u.sq r).coeFn_toLp
  apply tendstoInMeasure_ae_unique (e t)
  exact
    (e (min t T)).congr
      (fun n =>
        EventuallyEq.of_eq (native_martingale_truncated_grid_absorbs_horizon T t H X (n + 1)))
      EventuallyEq.rfl

theorem Row.input (u : Row F P T H X I) (x : VectorMG F P X a) (h : Regular F H) (j : ι) :
    Cross F P I (X j) (columns (contract a H) T j) := by
  let Y := cut T (X j)
  have y : Martingale Y F P := native_martingale_deterministic_stop (x.mg j) T
  let b := fun t ω i => a t ω i j
  have q (i : ι) : Cross F P (X i) Y (columns b T i) :=
    ((x.cov i j |>.flip).stop (x.mg i) (x.sq j) (x.sq i) (x.mg j) T).flip
  obtain ⟨K, hk, bb⟩ := x.bound
  have e :=
    u.product x h y (fun t => x.sq j _) (fun ω i => x.paths ω i j) hk
      (fun t ω i => bb t ω i j) q
  rw [min_self] at e
  let D : Proc Ω := fun t => X j t - Y t
  have d : Martingale D F P := (x.mg j).sub y
  have m :=
    native_martingale_left_multiply_after_zero d (s := T)
      (by intro r hr; simp [D, Y, cut, min_eq_left hr]) (I T) (u.mg.stronglyMeasurable T)
      (fun r => (u.sq T).integrable_mul ((x.sq j r).sub (x.sq j (min r T))))
  have eu := Martingale.add e m
  have bm (r : ℝ≥0) : StronglyMeasurable[F r] (columns (contract a H) T j r) := by
    have b₁ :=
      ((u.mg.stronglyMeasurable r).mul (y.stronglyMeasurable r)).sub
        (Martingale.stronglyMeasurable e r)
    convert b₁ using 1
    ext ω
    simp only [Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]
    rfl
  exact
    eu.congr
      (fun r => ((u.mg.stronglyMeasurable r).mul ((x.mg j).stronglyMeasurable r)).sub (bm r))
      (by
        intro r
        filter_upwards [u.stopped r] with ω he
        change
          I r ω * X j (min r T) ω - columns (contract a H) T j r ω +
              I T ω * (X j r ω - X j (min r T) ω) =
            I r ω * X j r ω - _
        rcases le_total r T with l | l
        · rw [min_eq_left l]; ring
        · rw [min_eq_right l] at he ⊢
          rw [he]; ring)

theorem Row.pair (u : Row F P T H X I) (v : Row F P R G X Y) (x : VectorMG F P X a)
    (h : Regular F H) (g : Regular F G) :
    Cross F P I Y (cut (min R T) (area (pairField H (contract a G)))) := by
  obtain ⟨K, hk, bb⟩ := x.bound
  obtain ⟨C, hc, gg⟩ := g.bound
  exact
    u.product x h v.mg v.sq
      (fun ω j => continuous_finsetSum _ fun i _ => (g.cont ω i).mul (x.paths ω i j))
      (show 0 ≤ (Fintype.card ι : ℝ) * (C * K) by positivity)
      (fun t ω j =>
        pairField_bound (H := G) (b := fun s z i => a s z i j) hc gg (fun s z i => bb s z i j)
          t ω)
      (fun j => (v.input x g j).flip)

end Bridge
end C201.AppendixB.Path
