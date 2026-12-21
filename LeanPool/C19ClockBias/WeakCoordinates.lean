/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.FiniteRegion

/-! # Regular coordinates for compact weak launches -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

/-- Regular coordinates at a weak launch. t is amplitude, never the time index.
They encode the very same two site fields even for a finite nonzero launch. -/
def radius (t : ℝ) (d : ℂ) : ℂ := 19 + (t:ℂ)^2*d
/-- Scaled change of axial density from its initial value 361. -/
def delta (t : ℝ) (d : ℂ) := 38*d.re + t^2*wt d
/-- Recover the two native components at launch amplitude t. -/
def encode (t : ℝ) (s : Slice) : Slice :=
  ⟨fun i => t*s.p i, fun i => radius t (s.c i)⟩
/-- Area component with the material amplitude factored out. -/
def product (t : ℝ) (s : Slice) (i : Site) := radius t (s.c i) * s.p i

/-- Material acceleration after extracting one power of t. -/
def rowP (t : ℝ) (s : Slice) (i : Site) :=
  -((wt (radius t (s.c i)) + t^2*wt (s.p i) : ℝ) : ℂ) * s.p i -
    2/361 * star (radius t (s.c i)) * lap (product t s) i

/-- Axial acceleration after extracting two powers of t. -/
def rowC (t : ℝ) (s : Slice) (i : Site) :=
  -((wt (s.p i) + 3*t^8*(delta t (s.c i))^5/19^8 : ℝ) : ℂ) * radius t (s.c i) -
    2/361 * star (s.p i) * lap (product t s) i - 2*lap s.c i

/-- Exact centered update in scaled coordinates. -/
def advance (t : ℝ) (x y : Slice) : Slice :=
  ⟨fun i => 2*y.p i - x.p i + (h:ℂ)^2 * rowP t y i,
   fun i => 2*y.c i - x.c i + (h:ℂ)^2 * rowC t y i⟩

theorem density_scale (t : ℝ) (d : ℂ) : wt (radius t d) - 361 = t^2 * delta t d := by
  simp [radius, delta, wt, Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem wt_scale (a : ℝ) (p : ℂ) : wt ((a:ℂ)*p) = a^2*wt p := by
  simp only [wt, Complex.normSq_mul, Complex.normSq_ofReal]; ring

theorem area_scale (t : ℝ) (s : Slice) (i : Site) :
    lap (area (encode t s)) i = t * lap (product t s) i := by
  simp only [lap, scalarC19Laplacian, area, encode, product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spring_scale (t : ℝ) (s : Slice) (i : Site) :
    lap (encode t s).c i = (t:ℂ)^2 * lap s.c i := by
  simp only [lap, scalarC19Laplacian, encode, radius, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem force_scale (t : ℝ) (s : Slice) (i : Site) :
    ap (encode t s) i = t*rowP t s i ∧ ac (encode t s) i = (t:ℂ)^2*rowC t s i := by
  constructor
  · rw [ap, area_scale]
    simp only [encode, wt_scale, rowP]; ring
  · rw [ac, area_scale, spring_scale]
    simp only [encode, density_scale, wt_scale, rowC, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring

theorem commute (t : ℝ) (x y : Slice) :
    step h (encode t x) (encode t y) = encode t (advance t x y) := by
  unfold step
  simp only [(force_scale _ _ _).1, (force_scale _ _ _).2]
  apply congrArg₂ Slice.mk
  · funext i; simp only [encode, advance]; ring
  · funext i; simp only [encode, advance, radius]; ring

/-- Free recurrence starting at a pair of scaled layers. -/
def solution (x y : Slice) (t : ℝ) : ℕ → Slice
  | 0 => x
  | 1 => y
  | n+2 => advance t (solution x y t n) (solution x y t (n+1))

/-- Coordinatewise continuity in the launch amplitude. -/
def Smooth (s : ℝ → Slice) : Prop :=
  ∀ i, Continuous (fun t => (s t).p i) ∧ Continuous (fun t => (s t).c i)

theorem step_cont {x y : ℝ → Slice} (hx : Smooth x) (hy : Smooth y) :
    Smooth (fun t => advance t (x t) (y t)) := by
  have xp (i) := (hx i).1
  have xc (i) := (hx i).2
  have yp (i) := (hy i).1
  have yc (i) := (hy i).2
  intro i
  constructor <;> simp only [advance, rowP, rowC, lap, scalarC19Laplacian, product,
    radius, delta, wt,
    Complex.normSq_apply] <;> fun_prop

theorem continuous_solution (x y : Slice) (n : ℕ) : Smooth (fun t => solution x y t n) := by
  induction n using Nat.twoStepInduction with
  | zero => intro i; simp only [solution]; exact ⟨continuous_const, continuous_const⟩
  | one => intro i; simp only [solution]; exact ⟨continuous_const, continuous_const⟩
  | more n a b => simp only [solution]; exact step_cont a b

end Dent.Transient
