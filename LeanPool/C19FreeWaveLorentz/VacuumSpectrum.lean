/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.VacuumQuadratic
public import LeanPool.C19FieldSectors.Stage1.OrbitTools
public import LeanPool.LatticeDiracDerivation.FinitePeriodicTangent

/-! # All polarizations of a finite periodic vacuum character -/

@[expose] public section

namespace LeanLorentz

open Stage1Native (c3ScaleComplex)
noncomputable section
open LeanEinstein.V37Substrate
open BigOperators

/-- Componentwise multiplication of a three-component field by one complex scalar. -/
abbrev complexScale (z : ℂ) (u : C3) : C3 := c3ScaleComplex z u

private theorem density_cscale (z : ℂ) (u : C3) :
    density (c3ScaleComplex z u) = Complex.normSq z * density u := by
  unfold density c3ScaleComplex
  simp_rw [Complex.normSq_mul]
  rw [Finset.mul_sum]

private theorem wedge_cscale (z : ℂ) (c u : C3) :
    wedge c (c3ScaleComplex z u) = c3ScaleComplex z (wedge c u) := by
  funext j
  fin_cases j <;> simp [wedge, c3ScaleComplex] <;> ring

private theorem mode_bond_density (z w : ℂ) (u : C3) (hz : Complex.normSq z = 1) :
    density (difference (c3ScaleComplex z u) (c3ScaleComplex (z * w) u)) =
      Complex.normSq (1 - w) * density u := by
  have he : difference (c3ScaleComplex z u) (c3ScaleComplex (z * w) u) =
      c3ScaleComplex (z * (-(1 - w))) u := by
    funext j
    simp [difference, c3ScaleComplex]
    ring
  rw [he, density_cscale, Complex.normSq_mul, hz, one_mul, Complex.normSq_neg]

/-- The two fields can have independently chosen complex three component
amplitudes on the same genuine finite-torus character. -/
def vacuumModeState {L : ℕ} [NeZero L] {k : LeanDirac.LatticeMomentum}
    (mode : LeanDirac.PeriodicC19FourierMode L k) (p d : C3) :
    State (PeriodicCubicSite L) :=
  ⟨fun i => c3ScaleComplex (mode.character i) p, fun i => c3ScaleComplex (mode.character i) d⟩

/-- A Fourier-mode velocity with separate amplitudes for the two native fields. -/
def vacuumModeVelocity {L : ℕ} [NeZero L] {k : LeanDirac.LatticeMomentum}
    (mode : LeanDirac.PeriodicC19FourierMode L k) (p d : C3) :
    Velocity (PeriodicCubicSite L) :=
  ⟨fun i => c3ScaleComplex (mode.character i) p, fun i => c3ScaleComplex (mode.character i) d⟩

theorem vacuum_mode_kinetic [NeZero L] {k : LeanDirac.LatticeMomentum}
    (mode : LeanDirac.PeriodicC19FourierMode L k) (p d : C3) :
    kinetic (vacuumModeVelocity mode p d) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) / 2 * (density p + density d) := by
  simp only [kinetic, vacuumModeVelocity, density_cscale, mode.normSq_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem modal_potential [Fintype S] (g : C19Lattice S)
    (character : S → ℂ) (step : C19Neighbor → ℂ)
    (hn : ∀ i, Complex.normSq (character i) = 1)
    (hs : ∀ i n, character (g.neighbor i n) = character i * step n)
    (c p d : C3) :
    vacuumQuadraticPotential g c
        ⟨fun i => c3ScaleComplex (character i) p, fun i => c3ScaleComplex (character i) d⟩ =
      (Fintype.card S : ℝ) / 2 *
        (chi0 ^ 2 * density p +
          (∑ n, c19Weight n * Complex.normSq (1 - step n)) / chi0 ^ 2 * density (wedge c p) +
          (∑ n, c19Weight n * Complex.normSq (1 - step n)) * density d) := by
  unfold vacuumQuadraticPotential
  simp only [density_cscale, hn, one_mul, wedge_cscale, hs, mode_bond_density]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : (∑ n, c19Weight n / (2 * chi0 ^ 2) *
        (Complex.normSq (1 - step n) * density (wedge c p))) =
      (∑ n, c19Weight n * Complex.normSq (1 - step n)) *
        (density (wedge c p) / (2 * chi0 ^ 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hd : (∑ n, c19Weight n / 2 * (Complex.normSq (1 - step n) * density d)) =
      (∑ n, c19Weight n * Complex.normSq (1 - step n)) * (density d / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hp, hd]
  field_simp [show chi0 ≠ 0 by norm_num [chi0]]

theorem vacuum_mode_quadratic [NeZero L]
    {k : LeanDirac.LatticeMomentum} (mode : LeanDirac.PeriodicC19FourierMode L k)
    (c p d : C3) :
    vacuumQuadraticPotential (periodicC19Geometry L) c (vacuumModeState mode p d) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) / 2 *
        (chi0 ^ 2 * density p + LeanDirac.c19TransportSymbol k / chi0 ^ 2 * density (wedge c p) +
          LeanDirac.c19TransportSymbol k * density d) := by
  exact modal_potential _ mode.character (LeanDirac.c19Character k) mode.normSq_one
    mode.neighbor_character c p d

/-- The three squared frequencies in the unrestricted vacuum quadratic action.
The middle branch has one complex Ψ direction, the massive transverse branch
has two, and the χ branch has all three complex χ directions. -/
def vacuumSquaredFrequencies (k : LeanDirac.LatticeMomentum) : ℝ × ℝ × ℝ :=
  (chi0 ^ 2, chi0 ^ 2 + LeanDirac.c19TransportSymbol k, LeanDirac.c19TransportSymbol k)

private theorem orthogonal_density (c b : C3) (z : ℂ)
    (h : (∑ j, star (c j) * b j) = 0) :
    density (fun j => z * c j + b j) = Complex.normSq z * density c + density b := by
  have hs : (∑ j, (z * c j * star (b j))) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) h
    have hsum : (∑ j, c j * star (b j)) = 0 := by
      simpa only [map_sum, map_mul, map_zero, Complex.star_def, Complex.conj_conj] using hconj
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_zero]
  unfold density
  simp only [Complex.normSq_add, Complex.normSq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.re_sum]
  change Complex.normSq z * (∑ j, Complex.normSq (c j)) +
    (∑ j, Complex.normSq (b j)) + 2 * (∑ j, (z * c j * star (b j))).re = _
  rw [hs]
  simp

/-- Exact diagonal quadratic potential, with arbitrary parallel, transverse,
and χ amplitudes simultaneously present on a native Fourier character. -/
theorem vacuum_mode_diagonal [NeZero L] {k : LeanDirac.LatticeMomentum}
    (mode : LeanDirac.PeriodicC19FourierMode L k) (c b d : C3) (z : ℂ)
    (hc : density c = chi0 ^ 2) (hb : (∑ j, star (c j) * b j) = 0) :
    vacuumQuadraticPotential (periodicC19Geometry L) c
        (vacuumModeState mode (fun j => z * c j + b j) d) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) / 2 *
        (chi0 ^ 2 * (Complex.normSq z * density c) +
          (chi0 ^ 2 + LeanDirac.c19TransportSymbol k) * density b +
          LeanDirac.c19TransportSymbol k * density d) := by
  have hw : wedge c (fun j => z * c j + b j) = wedge c b := by
    funext j
    fin_cases j <;> simp [wedge] <;> ring
  rw [vacuum_mode_quadratic, orthogonal_density c b z hb, hw, wedge_density_gram, hb, hc]
  simp only [map_zero, sub_zero]
  field_simp [show chi0 ≠ 0 by norm_num [chi0]]
  ring

/-- The diagonal modal action. In addition to the position coefficient,
this checks the kinetic coefficient and hence the three squared frequencies. -/
theorem vacuum_modal_action [NeZero L] {k : LeanDirac.LatticeMomentum}
    (mode : LeanDirac.PeriodicC19FourierMode L k) (c b d bv dv : C3) (z zv : ℂ)
    (hc : density c = chi0 ^ 2) (hb : (∑ j, star (c j) * b j) = 0)
    (hbv : (∑ j, star (c j) * bv j) = 0) :
    vacuumQuadraticAction (periodicC19Geometry L) c
        (vacuumModeState mode (fun j => z * c j + b j) d)
        (vacuumModeVelocity mode (fun j => zv * c j + bv j) dv) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) / 2 *
        (density c * (Complex.normSq zv - (vacuumSquaredFrequencies k).1 * Complex.normSq z) +
          (density bv - (vacuumSquaredFrequencies k).2.1 * density b) +
          (density dv - (vacuumSquaredFrequencies k).2.2 * density d)) := by
  rw [vacuumQuadraticAction, vacuum_mode_kinetic, orthogonal_density c bv zv hbv,
    vacuum_mode_diagonal mode c b d z hc hb]
  simp only [vacuumSquaredFrequencies]
  ring

end
end LeanLorentz
