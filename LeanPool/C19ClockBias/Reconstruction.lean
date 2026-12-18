/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Readout

/-! # From intensities to substrate history, energy and a signed current

Recovery assumes two initially uniform calibrated substrate layers and access
to the indicated spatial and temporal interference data. This is a reconstruction
identity. The current isolates the second component only under the stated zero
condition on the first.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

open Complex (I)

/-- Intensity and two quadratures of interference on each directed bond.
The readout knows neither the later χ values nor the inferred source. -/
structure Record where
  /-- Sum of the two material intensities at a site. -/
  power : Site → ℝ
  /-- Intensity after adding material samples at the two ends of a bond. -/
  sumPower : Site → C19Neighbor → ℝ
  /-- Intensity after rotating the neighboring sample by minus a quarter turn and adding. -/
  quarter : Site → C19Neighbor → ℝ

/-- Spatial interference record of the material field. -/
def measure (x : Duo) : Record :=
  ⟨fun i => wt (x.p i) + wt (x.u i),
   fun i j => wt (x.p i + x.p (nb i j)) + wt (x.u i + x.u (nb i j)),
   fun i j => wt (x.p i - I*x.p (nb i j)) + wt (x.u i - I*x.u (nb i j))⟩

/-- Complex scalar product recovered from the two quadratures. -/
def coherence (r : Record) (i : Site) (j : C19Neighbor) : ℂ :=
  ⟨(r.sumPower i j - r.power i - r.power (nb i j))/2,
   (r.quarter i j - r.power i - r.power (nb i j))/2⟩

theorem interference (x i j) :
    coherence (measure x) i j = star (x.p i)*x.p (nb i j) + star (x.u i)*x.u (nb i j) := by
  apply Complex.ext <;>
    simp [coherence, measure, wt, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Substrate acceleration reconstructed from intensities and a substrate layer. -/
def reactionFrom (r : Record) (c : Field) (i : Site) :=
  -((r.power i + 3*(wt (c i)-361)^5/19^8 : ℝ):ℂ)*c i -
    2/361*(24*(r.power i:ℂ)*c i -
      ∑ j, (c19Weight j:ℂ)*coherence r i j*c (nb i j)) - 2*lap c i

theorem from_power (x i) : reactionFrom (measure x) x.c i = reaction x i := by
  simp only [reactionFrom, reaction, ac, mean_lap, interference, area, probe, row]
  have q (z : ℂ) : (wt z:ℂ) = star z*z := (sq _).symm
  simp only [measure]; push_cast
  simp only [q]
  have t (g : Field) :
      (∑ j, (c19Weight j:ℂ)*(star (g i)*g (nb i j))*x.c (nb i j)) =
      star (g i) * ∑ j, (c19Weight j:ℂ)*(x.c (nb i j)*g (nb i j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib, t]
  ring

/-- Squared material increment from two powers and their coherent sum. -/
def kineticData (r s : Record) (b : Site → ℝ) (i : Site) :=
  2*(r.power i + s.power i) - b i

theorem kinetic_ok (x y i) :
    kineticData (measure x) (measure y) (beat x y) i =
      wt (y.p i - x.p i) + wt (y.u i - x.u i) := by
  simp [kineticData, measure, beat, wt, Complex.normSq_apply]
  ring

/-- Squared difference of oriented areas across one bond. -/
def areaData (r : Record) (c : Field) (i : Site) (j : C19Neighbor) :=
  wt (c i)*r.power i + wt (c (nb i j))*r.power (nb i j) -
    2*(star (c i)*c (nb i j)*coherence r i j).re

theorem cross (a b p q : ℂ) :
    wt (a*p-b*q) = wt a*wt p + wt b*wt q - 2*(star a*b*(star p*q)).re := by
  simp [wt, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem area_ok (x i j) :
    areaData (measure x) x.c i j =
      wt (area (row x) i - area (row x) (nb i j)) +
      wt (area (probe x) i - area (probe x) (nb i j)) := by
  rw [areaData, interference, mul_add, Complex.add_re]
  simp only [area, row, probe, cross, measure]
  ring

/-- Signed flow on an oriented bond in one material row. -/
def outflux (h : ℝ) (s : Slice) (i : Site) (d : C19Neighbor) : ℝ :=
  h^2 * (2/361) * c19Weight d * (star (area s (nb i d)) * area s i).im

/-- Signed second-row flow across the positive first-coordinate aperture. -/
def inward (s : Duo) (i : Site) : ℝ := -∑ j : C19Neighbor,
  if c19Coord 0 j = 1 then outflux h (probe s) i j else 0

/-- Uniform initial substrate calibration. -/
def reference : Field := fun _ => 19

/-- Only material intensities and spatial quadratures are supplied after the
two calibrated initial layers. -/
def recover (r : ℕ → Record) : ℕ → Field
  | 0 | 1 => reference
  | n+2 => fun i => 2*recover r (n+1) i - recover r n i +
      (h:ℂ)^2 * reactionFrom (r (n+1)) (recover r (n+1)) i

/-- Spatial records along a history. -/
def logOf (w : ℕ → Duo) (n : ℕ) := measure (w n)
/-- Two reference layers followed by the unforced recurrence. -/
def calibrated (w : ℕ → Duo) :=
  (w 0).c = reference ∧ (w 1).c = reference ∧ ∀ n, w (n+2) = tick (w n) (w (n+1))

theorem reconstruct {w} (a : calibrated w) (n : ℕ) : recover (logOf w) n = (w n).c := by
  induction n using Nat.twoStepInduction with
  | zero => exact a.1.symm
  | one => exact a.2.1.symm
  | more n b c =>
    funext i
    rw [recover, b, c, logOf]
    dsimp only
    rw [from_power, a.2.2 n]
    rfl

/-- Site energy reconstructed from spatial records and temporal beats. -/
def account (r : ℕ → Record) (t : ℕ → Site → ℝ) (n : ℕ) (i : Site) :=
  let c := recover r n
  let k := kineticData (r n) (r (n+1)) (t n) i
  let p := (r n).power i
  (k + wt (recover r (n+1) i - c i))/(2*h^2) +
    ((wt (c i)-361)^6/(4*19^8) + wt (c i)*p/2 + p^2/4) +
    ∑ j, c19Weight j * (areaData (r n) c i j/722 + wt (c (nb i j)-c i)/2)

/-- Reconstruction agrees with the full forward-interval site energy. -/
theorem audit {w} (a : calibrated w) (n i) :
    account (logOf w) (fun j => beat (w j) (w (j+1))) n i =
      nativeEnergy (fields (w n)) (fields (w (n+1))) i := by
  rw [transverse]
  simp only [account, reconstruct a]
  simp only [logOf, kinetic_ok, area_ok, h]
  rfl

/-- Bond current inferred from the calibrated history. -/
def current (r : ℕ → Record) (n : ℕ) (i : Site) (j : C19Neighbor) :=
  let c := recover r n
  h^2*(2/361)*c19Weight j *
    (star (c (nb i j)) * c i * star (coherence (r n) i j)).im

theorem current_ok {w} (a : calibrated w) (n i j) (e : (w n).p i = 0) :
    current (logOf w) n i j = outflux h (probe (w n)) i j := by
  simp only [current, reconstruct a, logOf, interference, e, star_zero, zero_mul, zero_add,
    outflux, area, probe, star_mul, star_star]
  congr 2
  ring

/-- Signed sum over bonds pointing toward positive first coordinate. -/
def aperture (r : ℕ → Record) n i :=
  -∑ j, if c19Coord 0 j = 1 then current r n i j else 0

theorem detector {w} (a : calibrated w) (n i) (e : (w n).p i = 0) :
    aperture (logOf w) n i = inward (w n) i := by
  simp only [aperture, inward, fun j => current_ok a n i j e]

end Dent.Dynamic
