/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Transport

/-! Compare a native per-site forward kinetic and directed spring diagnostic
with both real quadratures of the continuum face signal. These identities are
specific to this family. The general centered scheme has no energy claim here. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology
open Stage1Native Stage1Native.SharedAction
open LeanDirac (c19TransportSymbol c19PhaseAngle latticePhase)

variable {k : V} (m : Mode k)

/-- Sum of the squared semiaxes. -/
def strength := inner3 m.u m.u + inner3 m.v m.v

private theorem chord (θ δ : ℝ) :
    (Real.cos (θ+δ) - Real.cos θ)^2 + (Real.sin (θ+δ) - Real.sin θ)^2 =
      2 * (1 - Real.cos δ) := by
  have c := Real.cos_sub (θ+δ) θ
  rw [add_sub_cancel_left] at c
  linear_combination Real.sin_sq_add_cos_sq (θ+δ) + Real.sin_sq_add_cos_sq θ + 2 * c

private theorem component_chord (θ δ : ℝ) (j : Fin 3) :
    Complex.normSq (difference (carrier m (θ+δ)) (carrier m θ) j) =
    2*(1-Real.cos δ) * ((m.u j)^2 + (m.v j)^2) := by
  rw [← chord θ δ]
  simp only [Complex.normSq_apply, difference, carrier, profile, tangent,
    Complex.sub_re, Complex.sub_im]
  ring

theorem carrier_chord (θ δ : ℝ) :
    density (difference (carrier m (θ+δ)) (carrier m θ)) =
      2 * (1-Real.cos δ) * strength m := by
  simp only [density, Fin.sum_univ_three, component_chord, strength, inner3]
  ring

/-- The two directed copies touching a site occur in the incident variation.
With zero onsite energy the site's share of the potential is half that sum. -/
def sitePotential (e : ℝ) (n : ℕ) (i : CubicSite) :=
  let q := history m e n
  Stage1.incidentPotential infiniteGeometry q i (q.psi i) (q.chi i) / 2

/-- Forward kinetic reading from two consecutive layers of the vacuum carrier. -/
def siteKinetic (e : ℝ) (n : ℕ) (i : CubicSite) :=
  density (difference ((history m e (n+1)).chi i) ((history m e n).chi i)) / (2*tick^2)

theorem spring_only (e : ℝ) (n : ℕ) (i : CubicSite) :
    let q := history m e n
    sitePotential m e n i = chiSpatialIncidentEnergy infiniteGeometry q.chi i (q.chi i) / 2 := by
  let q := history m e n
  have z (l) : q.psi l = c3Zero := rfl
  have w (l) : wedge (q.chi l) (q.psi l) = c3Zero := by
    rw [z]; funext j; fin_cases j <;> simp [wedge,LeanDirac.c3Zero]
  have a : density (q.chi i) = 361 := carrier_density m _
  have b : density c3Zero = 0 := by simp [density, LeanDirac.c3Zero]
  have d : difference c3Zero c3Zero = c3Zero := by funext j; simp [difference,LeanDirac.c3Zero]
  change Stage1.incidentPotential infiniteGeometry q i (q.psi i) (q.chi i) / 2 = _
  rw [← Stage1.incident_is_native]
  unfold FlatClock.incident springSourceSitePotential cubeTraceSitePotential FlatClock.well
  simp only [w, d]
  norm_num [z, a, b]
  rfl

theorem site_potential_eq (e : ℝ) (n : ℕ) (i : CubicSite) :
    sitePotential m e n i = c19TransportSymbol (scale e k) * strength m / 2 := by
  rw [spring_only, c19TransportSymbol, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  let p := scale e k
  let θ := localPhase k e n i
  change LeanDirac.c19Weight d * density
    (difference (carrier m (latticePhase p (LeanDirac.infiniteC19Neighbor i d) -
      n * phaseStep k e)) (carrier m θ)) = _
  rw [LeanDirac.lattice_phase_neighbor, add_sub_right_comm]
  change LeanDirac.c19Weight d * density
    (difference (carrier m (θ + c19PhaseAngle p d)) (carrier m θ)) = _
  rw [carrier_chord, LeanDirac.c19Character, LeanDirac.normSq_one_sub_exp_I]
  exact (mul_assoc _ _ _).symm

theorem site_kinetic_eq (e : ℝ) (n : ℕ) (i : CubicSite) :
    siteKinetic m e n i = sitePotential m e n i := by
  rw [site_potential_eq]
  let θ := localPhase k e n i
  have step : (history m e (n+1)).chi i = carrier m (θ + -phaseStep k e) := by
    dsimp only [history, θ, localPhase]
    push_cast
    rw [add_mul, one_mul, sub_add_eq_sub_sub, sub_eq_add_neg _ (phaseStep k e)]
  unfold siteKinetic
  rw [step]
  change density (difference _ (carrier m θ)) / _ = _
  rw [carrier_chord, Real.cos_neg, phase_exact]
  unfold tick ApprovedLight.step
  ring

/-- A second real-channel reading is the quadrature at phase minus π/2
after subtracting the static offset. -/
theorem companion (θ : ℝ) (j : Fin 3) :
    (carrier m θ j).im = profile m (θ - Real.pi/2) j - m.bias j := by
  simp [carrier, tangent, profile, Real.sin_sub, Real.cos_sub]
  ring

theorem two_readings (θ : ℝ) :
    energy m θ + energy m (θ - Real.pi/2) = freq k ^ 2 * strength m := by
  have w (j : Fin 3) : tangent m θ j ^ 2 + tangent m (θ-Real.pi/2) j ^ 2 =
      (m.u j)^2 + (m.v j)^2 := by
    simp [tangent, Real.sin_sub, Real.cos_sub]
    linear_combination ((m.u j)^2 + (m.v j)^2) * Real.sin_sq_add_cos_sq θ
  rw [energy_formula, energy_formula, ← mul_add]
  congr 1
  unfold inner3 strength
  unfold inner3
  linear_combination w 0 + w 1 + w 2

theorem energy_limit (θ : ℝ) (n : ℕ) (i : CubicSite) :
    Tendsto (fun e => (siteKinetic m e n i + sitePotential m e n i) / e^2)
      (𝓝[≠] 0) (𝓝 (energy m θ + energy m (θ - Real.pi/2))) := by
  rw [two_readings, freq_sq]
  have eq : 12 * inner3 k k = LeanDirac.c19QuadraticSymbol k := by
    unfold LeanDirac.c19QuadraticSymbol inner3; ring
  rw [eq]
  apply ((symbol_limit k).mul_const (strength m)).congr'
  filter_upwards with e
  rw [site_kinetic_eq, site_potential_eq]
  ring

end
end LeanEinstein.Wave
