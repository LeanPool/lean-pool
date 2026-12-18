/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Transverse

/-! # Three-layer reconstruction of the instantaneous radial source

Three powers and two coherent sum powers suffice. A separate measurement
of the complex substrate or a division by the material amplitude is unnecessary.
The energy below uses the current layer and the forward interval.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

/-- Total material intensity. -/
def powerAt (y : Duo) (i : Site) := wt (y.p i) + wt (y.u i)

/-- Onsite energy from the squared substrate amplitude and total material intensity. -/
def onsiteEnergy (substratePower materialPower : ℝ) : ℝ :=
  (substratePower-361)^6/(4*19^8) + substratePower*materialPower/2 + materialPower^2/4

/-- Forward kinetic energy of both material components and the substrate. -/
def siteKinetic (x y : Duo) (i : Site) : ℝ :=
  (wt (y.p i-x.p i) + wt (y.u i-x.u i) + wt (y.c i-x.c i))/(2*h^2)

/-- Restriction of the existing site energy, retaining both directed area rows. -/
theorem transverse (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      siteKinetic x y i + onsiteEnergy (wt (x.c i)) (powerAt x i) +
      ∑ j, c19Weight j * ((wt (area (row x) i - area (row x) (nb i j)) +
        wt (area (probe x) i - area (probe x) (nb i j)))/722 +
        wt (x.c (nb i j)-x.c i)/2) := by
  have pd (p u q v : ℂ) : density (difference (xy p u) (xy q v)) = wt (q-p)+wt (v-u) := by
    simp [density, difference, xy, wt, Fin.sum_univ_succ]
  have cd (a b : ℂ) : density (difference (cz a) (cz b)) = wt (b-a) := by
    simp [density, difference, cz, wt, Fin.sum_univ_succ]
  have wd (p u a q v b : ℂ) :
      density (difference (wedge (cz a) (xy p u)) (wedge (cz b) (xy q v))) =
        wt (a*p-b*q)+wt (a*u-b*v) := by
    simp [density, difference, cz, xy, wedge, wt, Fin.sum_univ_succ, sub_eq_add_neg, add_comm]
  simp only [nativeEnergy, fields, pd, cd, Stage1.onsite, den_c, den_xy,
    V37Substrate.radialWell, Stage1.bond, wd, V37Substrate.chi0, area, row, probe, nb,
    siteKinetic, onsiteEnergy, powerAt, h]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro j _; ring

/-- Radial loading from the two material components and their oriented areas. -/
def loading (x : Duo) (i : Site) : ℝ :=
  wt (x.c i) * (wt (x.p i) + wt (x.u i)) +
    2/361 * ((star (area (row x) i) * lap (area (row x)) i).re +
      (star (area (probe x) i) * lap (area (probe x)) i).re)

/-- Radial substrate response after removing the native well and spring. -/
def drive (x y z : Field) (i : Site) : ℝ :=
  -(star (y i) * ((z i - 2*y i + x i) / (h:ℂ)^2 +
    ((3*(wt (y i)-361)^5/19^8 : ℝ):ℂ)*y i + 2*lap y i)).re

theorem live (x y : Duo) (i) :
    drive x.c y.c (tick x y).c i = loading y i := by
  have b : star (y.c i) * (((tick x y).c i - 2*y.c i + x.c i) / (h:ℂ)^2 +
      ((3*(wt (y.c i)-361)^5/19^8 : ℝ):ℂ)*y.c i + 2*lap y.c i) =
      -((wt (y.c i)*(wt (y.p i)+wt (y.u i)) : ℝ):ℂ) -
      (2/361:ℂ)*(star (area (row y) i)*lap (area (row y)) i +
        star (area (probe y) i)*lap (area (probe y)) i) := by
    simp only [tick, reaction, ac, row, probe, h, area, star_mul]
    push_cast
    rw [← sq (y.c i)]
    ring
  unfold drive loading
  rw [b]
  simp [Complex.mul_re]
  ring

/-- Power of the coherent sum of two material samples. -/
def beat (x y : Duo) (i : Site) :=
  wt (x.p i + y.p i) + wt (x.u i + y.u i)

/-- Real scalar product of the two complex material vectors. -/
def dot (x y : Duo) (i : Site) :=
  (star (y.p i)*x.p i).re + (star (y.u i)*x.u i).re

/-- Consecutive material powers and the power of their coherent sum. -/
def contrast (a b e : ℝ) := (e-a-b)/2
/-- Estimator using only powers, with the local quartic response subtracted. -/
def sample (a b c ab bc : ℝ) :=
  (2*b - contrast a b ab - contrast b c bc)/h^2 - b^2
/-- Estimator applied to three consecutive layers at one site. -/
def observed (x y z : Duo) (i : Site) :=
  sample (powerAt x i) (powerAt y i) (powerAt z i) (beat x y i) (beat y z i)

theorem pair (x y i) :
    contrast (powerAt x i) (powerAt y i) (beat x y i) = dot x y i := by
  simp [contrast, powerAt, beat, dot, wt, Complex.normSq_apply, Complex.mul_re]; ring

theorem exchange (x y i) : dot x y i = dot y x i := by
  simp [dot, Complex.mul_re]; ring

theorem one (a b l : ℂ) (p q : ℝ) :
    (star a * (-((p+q:ℝ):ℂ)*a - 2/361 * star b * l)).re =
      -(p+q)*wt a - 2/361*(star (b*a)*l).re := by
  have e : star a * (-((p+q:ℝ):ℂ)*a - 2/361 * star b * l) =
      -((p+q:ℝ):ℂ)*((wt a:ℝ):ℂ) - 2/361*(star (b*a)*l) := by
    rw [← sq, star_mul]; ring
  rw [e]
  simp [Complex.mul_re]

theorem acceleration (v : Duo) i :
    (star (v.p i)*left v i).re + (star (v.u i)*right v i).re =
      -loading v i - (powerAt v i)^2 := by
  have p : left v i = -((wt (v.c i)+powerAt v i:ℝ):ℂ)*v.p i -
      2/361*star (v.c i)*lap (area (row v)) i := by
    simp only [left, ap, row, powerAt]; push_cast; ring
  have u : right v i = -((wt (v.c i)+powerAt v i:ℝ):ℂ)*v.u i -
      2/361*star (v.c i)*lap (area (probe v)) i := by
    simp only [right, ap, probe, powerAt]; push_cast; ring
  rw [p, u, one, one]
  simp only [loading, powerAt, area, row, probe]; ring

theorem readout (x y : Duo) i :
    observed x y (tick x y) i = loading y i := by
  rw [observed, sample, pair, pair, exchange y]
  have e : dot (tick x y) y i = 2*powerAt y i-dot x y i+
      h^2*((star (y.p i)*left y i).re + (star (y.u i)*right y i).re) := by
    simp [pow_two, dot, tick, powerAt, wt, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im]; ring
  rw [e, acceleration, h]; ring

/-- Exact agreement with the radial substrate response for a free step. -/
theorem clocks (x y : Duo) i :
    observed x y (tick x y) i = drive x.c y.c (tick x y).c i := by
  rw [readout, live]

/-- Signed endpoint contribution used when summing in time. -/
def endpoint (x y : Duo) (i : Site) := (powerAt y i-dot x y i)/(2*h^2)
/-- Forward material kinetic energy. -/
def motion (y z : Duo) i := (wt (z.p i-y.p i) + wt (z.u i-y.u i))/(2*h^2)

theorem endpoint_identity (x y z : Duo) i :
    observed x y z i/2 - motion y z i =
      endpoint x y i - endpoint y z i - (powerAt y i)^2/2 := by
  rw [observed, sample, pair, pair]
  simp [motion, endpoint, h, powerAt, dot, wt, Complex.normSq_apply, Complex.mul_re]; ring

end Dent.Dynamic
