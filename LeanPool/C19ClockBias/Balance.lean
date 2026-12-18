/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Readout

/-! # Exact local balance of readout and energy

Separating an endpoint difference, a directed spatial difference and
a nonnegative cost makes both the sign test and the cancellation precise.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

/-- Sum of weighted squared changes across adjacent bonds. -/
def grad (v : Field) (i : Site) :=
  ∑ j, c19Weight j * wt (v i-v (nb i j))

theorem identity (v : Field) (i : Site) :
    grad v i = (∑ j, c19Weight j * (wt (v (nb i j))-wt (v i))) +
      2*(star (v i)*lap v i).re := by
  simp only [grad, lap, scalarC19Laplacian, nb, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [wt, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Second area row and substrate spring portion of the energy. -/
def remainder (x : Duo) (i : Site) :=
  ∑ j, c19Weight j * (wt (area (probe x) i-area (probe x) (nb i j))/722 +
    wt (x.c (nb i j)-x.c i)/2)

theorem partition (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      (wt (y.p i-x.p i) + wt (y.u i-x.u i) + wt (y.c i-x.c i))/(2*(1/19:ℝ)^2) +
      ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*(wt (x.p i)+wt (x.u i))/2 +
        (wt (x.p i)+wt (x.u i))^2/4) +
      (grad (area (row x)) i/722 + remainder x i) := by
  rw [transverse, grad, Finset.sum_div, remainder, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem weight_pos (d : C19Neighbor) : 0 < c19Weight d := by
  norm_num [c19Weight, LeanDirac.c19Weight]; split <;> norm_num

/-- Nonnegative terms remaining after subtracting endpoint and bond differences. -/
def stored (y z : Duo) (i : Site) :=
  wt (z.c i-y.c i)/(2*h^2) + (wt (y.c i)-361)^6/(4*19^8) +
    grad y.c i/2 + 3*(powerAt y i)^2/4
/-- Weighted difference of two intensities, summed over the neighbors. -/
def transfer (f : Field) (i : Site) :=
  ∑ j, c19Weight j * (wt (f i) - wt (f (nb i j)))
/-- Spatial contribution from both material rows. -/
def edge (y : Duo) (i : Site) :=
  (transfer (area (row y)) i + transfer (area (probe y)) i)/722

theorem paid (y z : Duo) (i) : 3*(powerAt y i)^2/4 ≤ stored y z i := by
  have a : 0 ≤ grad y.c i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (weight_pos j).le (Complex.normSq_nonneg _)
  have b : 0 ≤ wt (z.c i-y.c i) := Complex.normSq_nonneg _
  unfold stored
  exact le_add_of_nonneg_left (by positivity)

theorem transfer_eq (f : Field) i :
    transfer f i = 2*(star (f i)*lap f i).re - grad f i := by
  rw [identity, transfer, show ∀ a b : ℝ, a-(b+a) = -b from fun a b => by ring,
      ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem space (y z : Duo) i :
    loading y i/2 - nativeEnergy (fields y) (fields z) i =
      edge y i - motion y z i - stored y z i + (powerAt y i)^2/2 := by
  have r : remainder y i = grad (area (probe y)) i/722 + grad y.c i/2 := by
    rw [remainder, grad, grad, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show wt (y.c (nb i j)-y.c i) = wt (y.c i-y.c (nb i j)) by
      simp [wt, Complex.normSq_apply]; ring]
    ring
  rw [partition, r, edge, transfer_eq, transfer_eq]
  unfold loading motion stored powerAt h
  ring

/-- Exact signed error at one site, with no spatial cancellation assumed. -/
theorem local_balance (x y : Duo) i :
    observed x y (tick x y) i - nativeEnergy (fields y) (fields (tick x y)) i =
      endpoint x y i - endpoint y (tick x y) i + edge y i - stored y (tick x y) i := by
  have a := space y (tick x y) i
  have b := endpoint_identity x y (tick x y) i
  rw [readout] at b ⊢
  linarith only [a, b]

end Dent.Dynamic
