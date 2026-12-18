/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.WeakCoordinates
public import LeanPool.C19ClockBias.FoldedGrid

/-! # Local certificates for both fields in the weak limit -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

/-- The real part of the χ coefficient suffices because the control is real.
Both quadratures of Ψ enter the quadratic source. -/
structure Col where
  /-- Real material profile. -/
  u : Axis
  /-- Imaginary material profile. -/
  v : Axis
  /-- Scaled axial density deficit profile. -/
  f : Pair

/-- Agreement with the coefficient tables on a finite box. -/
def holds (s : Slice) (n r : ℕ) (w : Col) : Prop :=
  ∀ i, inside r i →
    (s.p i).re = line w.u i ∧ (s.p i).im = line w.v i ∧
    38*361^n*(s.c i).re = -(pairs w.f i : ℝ)

/-- Material recurrence for one folded coordinate. -/
def goodP (x y z : Axis) (j : K) : Prop :=
  361*z j = 361*(y j - x j) - 2*A y j

/-- Negative centered second difference across three profiles. -/
def diff (x y z : Axis) (j : K) := 2*y j - x j - z j
/-- Pair contribution to the quadratic material source. -/
def pol (u v : Axis) (j k : K) :=
  u j*v j + u k*v k + 2*(u j*v k + u k*v j)

/-- Axial recurrence including both material quadratures. -/
def goodD (n : ℕ) (x y z : Col) (j k : K) : Prop :=
  z.f j k = 722*y.f j k - 361^2*x.f j k - 2*B y.f j k +
    361^(n + 2) * (pol y.u (diff x.u y.u z.u) j k + pol y.v (diff x.v y.v z.v) j k)

theorem certP {x y z : Axis} (h : ∀ j, goodP x y z j) (i : Site) :
    (361 : ℝ)*line z i = 361*((line y i : ℝ) - line x i) - 2*line (A y) i := by
  have e : 361*line z i = 361*(line y i - line x i) - 2*line (A y) i := by
    unfold goodP at h
    unfold line
    linear_combination h (idx i 0) + h (idx i 1) + h (idx i 2)
  exact_mod_cast e

theorem pol_sum (x y z : Axis) (i : Site) :
    pairs (pol y (diff x y z)) i = 2 * line y i * (2*line y i - line x i - line z i) := by
  simp only [pairs, pol, diff, line]; ring

theorem certD {x y z : Col} {n : ℕ} (h : ∀ j k, goodD n x y z j k) (i : Site) :
    (pairs z.f i : ℝ) = 722*pairs y.f i - 361^2*pairs x.f i - 2*pairs (B y.f) i +
      361^(n + 2)*(2*(line y.u i : ℝ)*(2*line y.u i-line x.u i-line z.u i) +
        2*(line y.v i : ℝ)*(2*line y.v i-line x.v i-line z.v i)) := by
  have e : pairs z.f i = 722*pairs y.f i - 361^2*pairs x.f i - 2*pairs (B y.f) i +
      361^(n + 2)*(pairs (pol y.u (diff x.u y.u z.u)) i +
        pairs (pol y.v (diff x.v y.v z.v)) i) := by
    unfold goodD at h
    unfold pairs
    linear_combination h (idx i 0) (idx i 1) + h (idx i 1) (idx i 2) + h (idx i 2) (idx i 0)
  rw [pol_sum, pol_sum] at e
  exact_mod_cast e

theorem lift_lap {n : ℕ} {i : Site} (hi : inside n i) (F : Field) (g : Site → ℤ)
    (a : ℝ) (proj : ℂ →ₗ[ℝ] ℝ)
    (e : ∀ j, inside (n + 1) j → a * proj (F j) = (g j : ℝ)) :
    a * proj (lap F i) = (ZL g i : ℝ) := by
  unfold lap scalarC19Laplacian ZL
  rw [map_sum, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Complex.real_smul, map_smul, map_sub, smul_eq_mul, mul_left_comm, mul_sub]
  simp only [← show nb i d = infiniteGeometry.neighbor i d from rfl, e i (inc hi (by omega)),
    e _ (outer hi d), Int.cast_mul, Int.cast_sub,
    Stage2.Stencil.c19_weight_is_integer_weight]

theorem complex_rows (x y : Slice) (i : Site) :
    let p := y.p i
    let z := (advance 0 x y).p i
    361*z = 361*(p - x.p i) - 2*lap y.p i ∧
    (advance 0 x y).c i = 2*y.c i - x.c i - 2/361 * lap y.c i -
      star p*(2*p-x.p i-z)/19 := by
  have pa : lap (product 0 y) i = 19 * lap y.p i := by
    simp only [product, lap, scalarC19Laplacian, radius, Complex.ofReal_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have wn (r : ℂ) : (wt r : ℂ) = star r * r := by
    apply Complex.ext <;> simp [wt, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  have w19 : wt 19 = 361 := by norm_num [wt, Complex.normSq_apply]
  simp only [advance, rowP, rowC, pa, radius]
  norm_num [h, w19]
  simp only [wn, Complex.star_def]
  constructor <;> ring

theorem scalar_step (x y : Slice) (i : Site) :
    let p := y.p i
    let z := (advance 0 x y).p i
    361*z.re = 361*(p.re - (x.p i).re) - 2*(lap y.p i).re ∧
    361*z.im = 361*(p.im - (x.p i).im) - 2*(lap y.p i).im ∧
    ((advance 0 x y).c i).re = 2*(y.c i).re - (x.c i).re - 2/361 * (lap y.c i).re -
      (p.re*(2*p.re-(x.p i).re-z.re) + p.im*(2*p.im-(x.p i).im-z.im))/19 := by
  obtain ⟨a, b⟩ := complex_rows x y i
  refine ⟨?_, ?_, ?_⟩
  · simpa [Complex.mul_re] using congrArg Complex.re a
  · simpa [Complex.mul_im] using congrArg Complex.im a
  · rw [b]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- Project both material quadratures through one C19 neighbourhood. -/
theorem materialLaplacian {r n : ℕ} {y : Slice} {v : Col} {i : Site}
    (hi : inside r i) (hy : holds y n (r + 1) v) :
    (lap y.p i).re = line (A v.u) i ∧ (lap y.p i).im = line (A v.v) i := by
  constructor
  · have t := lift_lap hi y.p (line v.u) 1 Complex.reLm
      (fun j e => by rw [one_mul]; exact (hy j e).1)
    rw [one_mul, line_lap] at t
    exact t
  · have t := lift_lap hi y.p (line v.v) 1 Complex.imLm
      (fun j e => by rw [one_mul]; exact (hy j e).2.1)
    rw [one_mul, line_lap] at t
    exact t

theorem lift {r n : ℕ} {x y : Slice} {u v w : Col}
    (hx : holds x n r u) (hy : holds y (n + 1) (r + 1) v)
    (cu : ∀ j, goodP u.u v.u w.u j) (cv : ∀ j, goodP u.v v.v w.v j)
    (cd : ∀ j k, goodD n u v w j k) :
    holds (advance 0 x y) (n + 2) r w := by
  intro i hi
  obtain ⟨pr, pi⟩ := materialLaplacian hi hy
  have pc : -(38*361^(n + 1))*(lap y.c i).re = pairs (B v.f) i := by
    have t := lift_lap hi y.c (pairs v.f) (-(38*361^(n + 1))) Complex.reLm
      (fun j e => by rw [neg_mul]; exact neg_eq_iff_eq_neg.mpr (hy j e).2.2)
    rw [pair_lap] at t
    exact t
  obtain ⟨xp, xq, xc⟩ := hx i hi
  obtain ⟨yp, yq, yc⟩ := hy i (inc hi (by omega))
  obtain ⟨a, b, c⟩ := scalar_step x y i
  rw [xp, yp, pr] at a
  rw [xq, yq, pi] at b
  have zp := mul_left_cancel₀ (by norm_num : (361 : ℝ) ≠ 0) (a.trans (certP cu i).symm)
  have zq := mul_left_cancel₀ (by norm_num : (361 : ℝ) ≠ 0) (b.trans (certP cv i).symm)
  refine ⟨zp, zq, ?_⟩
  rw [xp, xq, yp, yq, zp, zq] at c
  rw [c, certD cd]
  simp only [pow_succ] at xc yc pc ⊢
  linear_combination 722*yc - 361^2*xc + 2*pc

/-- All finite recurrence identities required for one step. -/
def certificate (n : ℕ) (x y z : Col) :=
  (∀ j, goodP x.u y.u z.u j) ∧ (∀ j, goodP x.v y.v z.v j) ∧ (∀ j k, goodD n x y z j k)

instance (n x y z) : Decidable (certificate n x y z) := by
  unfold certificate goodP goodD
  infer_instance

end Dent.Transient
