/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Frame
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Beta
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Homological

/-!
# Planar quartic torsion: the rotated quartic family

Blueprint P, Part 11b (`stepP:p11b:bt-nf`, `stepP:p11b:bf-gram`).  The rotated physical quartic
`z ↦ p11cQuartic (p11cCoeffs p (p.axes I)) (p11cRotateSlow (p11cFrame p (p.axes I)) z)` is a
`QuarticFamily` over every open set of actions inside the frame domain: the Gram form of the rotated
quartic is again a combination `p11cQuartic c'` of the six basic quartics with coefficients that
are polynomial in the frame entries, and `quartic_extract` expands each basic quartic in the
monomials.  The nonresonance `p11cNR4` of the frequency `2σ` follows from `p11cPhi4 ≠ 0`.
-/

@[expose] public noncomputable section

open Set Metric Real Function Filter
open scoped Topology

namespace KAM.Planetary

open KAM KAM.Kepler KAM.Planetary.PlanarCharacters

/-- Coefficients of the rotated quartic in the six basic quartics. -/
def p11cBRotC (c : Fin 6 → ℝ) (g s : ℝ) : Fin 6 → ℝ :=
  ![c 0 * g ^ 4 + c 1 * s ^ 4 + c 2 * g ^ 2 * s ^ 2 + c 3 * g ^ 2 * s ^ 2 + c 4 * g ^ 3 * s +
      c 5 * g * s ^ 3,
    c 0 * s ^ 4 + c 1 * g ^ 4 + c 2 * g ^ 2 * s ^ 2 + c 3 * g ^ 2 * s ^ 2 - c 4 * g * s ^ 3 -
      c 5 * g ^ 3 * s,
    2 * c 0 * g ^ 2 * s ^ 2 + 2 * c 1 * g ^ 2 * s ^ 2 + c 2 * g ^ 4 + c 2 * s ^ 4 -
      2 * c 3 * g ^ 2 * s ^ 2 - c 4 * g ^ 3 * s + c 4 * g * s ^ 3 + c 5 * g ^ 3 * s -
      c 5 * g * s ^ 3,
    4 * c 0 * g ^ 2 * s ^ 2 + 4 * c 1 * g ^ 2 * s ^ 2 - 4 * c 2 * g ^ 2 * s ^ 2 + c 3 * g ^ 4 -
      2 * c 3 * g ^ 2 * s ^ 2 + c 3 * s ^ 4 - 2 * c 4 * g ^ 3 * s + 2 * c 4 * g * s ^ 3 +
      2 * c 5 * g ^ 3 * s - 2 * c 5 * g * s ^ 3,
    -4 * c 0 * g ^ 3 * s + 4 * c 1 * g * s ^ 3 + 2 * c 2 * g ^ 3 * s - 2 * c 2 * g * s ^ 3 +
      2 * c 3 * g ^ 3 * s - 2 * c 3 * g * s ^ 3 + c 4 * g ^ 4 - 3 * c 4 * g ^ 2 * s ^ 2 +
      3 * c 5 * g ^ 2 * s ^ 2 - c 5 * s ^ 4,
    -4 * c 0 * g * s ^ 3 + 4 * c 1 * g ^ 3 * s - 2 * c 2 * g ^ 3 * s + 2 * c 2 * g * s ^ 3 -
      2 * c 3 * g ^ 3 * s + 2 * c 3 * g * s ^ 3 + 3 * c 4 * g ^ 2 * s ^ 2 - c 4 * s ^ 4 +
      c 5 * g ^ 4 - 3 * c 5 * g ^ 2 * s ^ 2]

theorem p11cB_quartic_rot (c : Fin 6 → ℝ) (g s : ℝ) (w : Phase 2) :
    p11cQuartic c (p11cRotateSlow !![g, -s; s, g] w) = p11cQuartic (p11cBRotC c g s) w := by
  rw [p11c_quartic_rotateSlow_gram]
  simp only [p11cQuartic, p11cPairDot, p11cBetaGram]
  simp [p11cBRotC]
  ring

/-- The basic quartics are real combinations of the monomials. -/
theorem p11cB_basic_extract (k : Fin 6) :
    ∃ γ : (Fin 4 → Fin 5) → ℝ, ∀ z : Phase 2, p11cQuartic (Pi.single k 1) z =
      ∑ a ∈ charIdx, γ a * p11cMonomial (fun i => (a i).val) z := by
  let P : Fin 6 → MvPolynomial (Fin 4) ℂ := fun k =>
    open MvPolynomial in
    match k with
    | 0 => (X 0 ^ 2 + X 1 ^ 2) ^ 2
    | 1 => (X 2 ^ 2 + X 3 ^ 2) ^ 2
    | 2 => (X 0 ^ 2 + X 1 ^ 2) * (X 2 ^ 2 + X 3 ^ 2)
    | 3 => (X 0 * X 2 + X 1 * X 3) ^ 2
    | 4 => (X 0 ^ 2 + X 1 ^ 2) * (X 0 * X 2 + X 1 * X 3)
    | 5 => (X 2 ^ 2 + X 3 ^ 2) * (X 0 * X 2 + X 1 * X 3)
  have hP : ∀ z : Phase 2, (p11cQuartic (Pi.single k 1) z : ℂ) =
      MvPolynomial.eval (quarticVec z) (P k) := by
    intro z
    fin_cases k <;>
      simp [P, p11cQuartic, p11cPairDot, quarticVec]
  have hh : ∀ (z : Phase 2) (t : ℝ), (p11cQuartic (Pi.single k 1) (t • z) : ℂ) =
      (t : ℂ) ^ 4 * (p11cQuartic (Pi.single k 1) z : ℂ) := by
    intro z t
    fin_cases k <;>
      simp [p11cQuartic, p11cPairDot] <;> ring
  obtain ⟨c, hc⟩ := quartic_extract (fun z => (p11cQuartic (Pi.single k 1) z : ℂ)) (P k) hP hh
  refine ⟨fun a => (c a).re, fun z => ?_⟩
  have := congrArg Complex.re (hc z)
  simp only [Complex.ofReal_re, Complex.re_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_re (p11cMonomial (fun i => (a i).val) z)]
  rw [Complex.re_mul_ofReal]

/-- A quartic with analytic coefficients in the six basic quartics is a `QuarticFamily`. -/
theorem p11cB_family_of_coeffs {O : Set (Fin 2 → ℝ)} (c : (Fin 2 → ℝ) → Fin 6 → ℝ)
    (hc : ∀ k, AnalyticOnNhd ℝ (fun I => c I k) O) :
    ∃ F : QuarticFamily O, ∀ I z, F.eval I z = p11cQuartic (c I) z := by
  choose γ hγ using p11cB_basic_extract
  obtain ⟨F, hF⟩ := quartic_of_coeffs (O := O) (fun b I => ∑ k, c I k * γ k b) (fun b => by
    exact Finset.analyticOnNhd_fun_sum _ fun k _ => (hc k).mul (fun _ _ => analyticAt_const))
  refine ⟨F, fun I z => ?_⟩
  rw [hF]
  simp_rw [Finset.sum_mul, Finset.sum_comm (s := charIdx) (t := (Finset.univ : Finset (Fin 6)))]
  have hq : p11cQuartic (c I) z = ∑ k, c I k * p11cQuartic (Pi.single k 1) z := by
    simp only [p11cQuartic, Fin.sum_univ_six, Pi.single_apply]
    simp
    ring
  rw [hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hγ k z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end KAM.Planetary

end
