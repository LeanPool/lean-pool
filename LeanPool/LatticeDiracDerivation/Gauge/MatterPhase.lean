/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Longitudinal
public import LeanPool.LatticeDiracDerivation.Gauge.Source

/-! # Native matter phase symmetry and current -/

@[expose] public section
namespace LeanGauge.Matter
open LeanDirac
noncomputable section
variable {S E : Type}

/-- Infinitesimal matter rotation with arbitrary real site angles. -/
def rotation (s : State S) (a : S → ℝ) : S → C3 :=
  fun x i => a x * Complex.I * s.psi x i

/-- Oriented area of an ordered pair of complex values. -/
def cross (u v : ℂ) : ℝ := (star u * v).im

/-- Outward flux of one directed action term. Its reverse is counted separately. -/
def flux (s : State S) (e : Bond S) :=
  -(e.weight / 19^2) * ∑ i, cross (area s i e.source) (area s i e.target)

/-- Time - link charge for the centered update. -/
def charge (h : ℝ) (s t : State S) (x : S) :=
  (∑ i, cross (s.psi x i) (t.psi x i)) / h

theorem link_response (s : State S) (e : Bond S) :
    bondCurrent 19 s e (fun _ _ => 1) 1 = flux s e := by
  have aux (u v : ℂ) : response u v 1 = -2 * cross u v := by
    simp [response, cross, Complex.mul_im]
    ring
  simp only [bondCurrent, one_mul, aux, flux, ← Finset.mul_sum]
  ring

private theorem spin_wedge (s : State S) (a : S → ℝ) (x : S) (i : Fin 3) :
    wedgeFirstVariation s ⟨rotation s a, 0⟩ x i = a x * Complex.I * area s i x := by
  fin_cases i <;> simp [wedgeFirstVariation, rotation, area, c3Add, wedge] <;> ring

theorem bond_rotation (s : State S) (a : S → ℝ) (e : Bond S) :
    exteriorAreaBondFirstVariation 19 s ⟨rotation s a,0⟩ e =
      (a e.source - a e.target) * flux s e := by
  have aux (u v : ℂ) (x y : ℝ) :
      ((v - u) * star (y * Complex.I * v - x * Complex.I * u)).re =
        (y - x) * cross u v := by
    simp [cross, Complex.mul_re, Complex.mul_im]
    ring
  unfold exteriorAreaBondFirstVariation c3RealPair bondAreaFirstVariation bondAreaDifference
  simp only [difference, spin_wedge]
  change e.weight / 19^2 * (∑ i, ((area s i e.target - area s i e.source) *
      star (a e.target * Complex.I * area s i e.target -
        a e.source * Complex.I * area s i e.source)).re) = _
  simp only [aux, ← Finset.mul_sum, flux]
  ring

variable [Fintype S] [Fintype E]

/-- A constant unit phase rotates both the field and its velocity in the native Lagrangian. -/
theorem global_symmetry (s : State S) (v : Velocity S) (G : C19Lattice S)
    (g : ℂ) (hg : Complex.normSq g = 1) :
    substrateLagrangian 19 1 (twist s (fun _ => g))
      ⟨fun x i => g * v.psiDot x i, v.chiDot⟩ (c19Bond G) =
    substrateLagrangian 19 1 s v (c19Bond G) := by
  have hn : g ≠ 0 := by intro h; simp [h] at hg
  have hs := local_symmetry 19 s G (fun _ _ => 1) (fun _ => g) (fun _ => hg)
  have eq : shift (fun _ : S => g) (fun _ _ => 1) = fun _ _ => 1 := by
    funext x y
    simp [shift, hn]
  rw [eq, linked_reduction, linked_reduction] at hs
  unfold substrateC19Potential at hs
  unfold substrateLagrangian
  rw [hs]
  simp [kinetic, density, hg]

/-- First variation in the matter field alone. -/
def variation (s : State S) (b : E → Bond S) (v : S → C3) :=
  substratePotentialFirstVariation 19 s ⟨v,0⟩ b

theorem phase_variation (s : State S) (b : E → Bond S) (a : S → ℝ) :
    variation s b (rotation s a) =
      ∑ j, (a (b j).source - a (b j).target) * flux s (b j) := by
  have site (x : S) : substrateSitePotentialFirstVariation 19 s ⟨rotation s a,0⟩ x = 0 := by
    have aux (u : ℂ) : (u * star (a x * Complex.I * u)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    simp only [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      c3RealPair, rotation, aux]
    simp
  have spring (e : Bond S) : substrateChiSpringBondFirstVariation s ⟨rotation s a,0⟩ e = 0 := by
    simp [substrateChiSpringBondFirstVariation, chiBondFirstVariation, difference, c3RealPair]
  simp [variation, substratePotentialFirstVariation, site, spring, bond_rotation]

/-- The equality is about the actual imported potential. -/
theorem phase_derivative (s : State S) (b : E → Bond S) (a : S → ℝ) :
    AnalyticHasDerivAt (fun t => substratePotential 19 (stateLine s ⟨rotation s a,0⟩ t) b)
      (∑ j, (a (b j).source - a (b j).target) * flux s (b j)) 0 := by
  rw [← phase_variation]
  exact substrate_potential_hasDerivAt _ _ _ _

end
end LeanGauge.Matter
