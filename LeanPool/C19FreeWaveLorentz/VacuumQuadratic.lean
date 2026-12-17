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

public import LeanPool.C19FreeWaveLorentz.CanonicalAction

/-! # Exact extraction of the vacuum quadratic energy -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open Stage1Native (c3Add c3ScaleReal c3Line c3RealPair stateLine)
open BigOperators Filter Topology

/-- A uniform vacuum with all complex χ orientations admitted. -/
def vacuum (c : C3) : State S :=
  ⟨fun _ => 0, fun _ => c⟩

private theorem density_scale (t : ℝ) (a : C3) :
    density (c3ScaleReal t a) = t ^ 2 * density a := by
  unfold density c3ScaleReal LeanDirac.c3ScaleReal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

private theorem density_line (t : ℝ) (c a : C3) :
    density (c3Line c a t) = density c + 2 * t * c3RealPair c a + t ^ 2 * density a := by
  have h := Stage1Native.density_quadratic_line_exact c a Stage1Native.c3Zero t
  simpa [LeanDirac.c3QuadraticLine, LeanDirac.c3Line, LeanDirac.c3Zero,
    LeanDirac.c3RealPair, density] using h

private theorem wedge_scale_right (t : ℝ) (c a : C3) :
    wedge c (c3ScaleReal t a) = c3ScaleReal t (wedge c a) := by
  funext j
  fin_cases j <;> simp [wedge, LeanDirac.c3ScaleReal] <;> ring

private theorem difference_scale (t : ℝ) (a b : C3) :
    difference (c3ScaleReal t a) (c3ScaleReal t b) = c3ScaleReal t (difference a b) := by
  funext j
  simp [difference, LeanDirac.c3ScaleReal, mul_sub]

private theorem difference_lines (t : ℝ) (c a b : C3) :
    difference (c3Line c a t) (c3Line c b t) = c3ScaleReal t (difference a b) := by
  funext j
  simp [difference, LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal, mul_sub]

private theorem vacuum_line_psi (c : C3) (u : State S) (t : ℝ) (i : S) :
    (stateLine (vacuum c) u t).psi i = c3ScaleReal t (u.psi i) := by
  funext j
  simp [stateLine, vacuum, LeanDirac.c3Line, LeanDirac.c3Add]

private theorem vacuum_line_chi (c : C3) (u : State S) (t : ℝ) (i : S) :
    (stateLine (vacuum c) u t).chi i = c3Line c (u.chi i) t := rfl

/-- The exact potential with the common quadratic amplitude factor removed.
This function remains defined at zero amplitude by a polynomial expression. -/
def vacuumEnergyFactor [Fintype S] (g : C19Lattice S)
    (c : C3) (u : State S) (t : ℝ) : ℝ :=
  (∑ i, (t ^ 4 * (2 * c3RealPair c (u.chi i) + t * density (u.chi i)) ^ 6 / (4 * chi0 ^ 8) +
    density (c3Line c (u.chi i) t) * density (u.psi i) / 2 +
    t ^ 2 * density (u.psi i) ^ 2 / 4)) +
  (∑ e : C19Edge S, c19Weight e.2 / (2 * chi0 ^ 2) *
    density (difference (wedge (c3Line c (u.chi e.1) t) (u.psi e.1))
      (wedge (c3Line c (u.chi (g.neighbor e.1 e.2)) t)
        (u.psi (g.neighbor e.1 e.2))))) +
  ∑ e : C19Edge S, c19Weight e.2 / 2 *
    density (difference (u.chi e.1) (u.chi (g.neighbor e.1 e.2)))

theorem vacuum_potential_factor [Fintype S] (g : C19Lattice S)
    (c : C3) (hc : density c = chi0 ^ 2) (u : State S) (t : ℝ) :
    potential g (stateLine (vacuum c) u t) = t ^ 2 * vacuumEnergyFactor g c u t := by
  unfold potential vacuumEnergyFactor
  simp only [vacuum_line_psi, vacuum_line_chi, wedge_scale_right, difference_scale,
    difference_lines, density_scale, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have h : density (c3Line c (u.chi i) t) - chi0 ^ 2 =
          t * (2 * c3RealPair c (u.chi i) + t * density (u.chi i)) := by
        rw [density_line, hc]
        ring
      rw [radialWell, h]
      ring
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The coefficient of squared amplitude in the full potential. -/
def vacuumQuadraticPotential [Fintype S] (g : C19Lattice S) (c : C3) (u : State S) : ℝ :=
  (∑ i, chi0 ^ 2 * density (u.psi i) / 2) +
  (∑ e : C19Edge S, c19Weight e.2 / (2 * chi0 ^ 2) *
    density (difference (wedge c (u.psi e.1)) (wedge c (u.psi (g.neighbor e.1 e.2))))) +
  ∑ e : C19Edge S, c19Weight e.2 / 2 *
    density (difference (u.chi e.1) (u.chi (g.neighbor e.1 e.2)))

theorem vacuum_factor_at_zero [Fintype S] (g : C19Lattice S)
    (c : C3) (hc : density c = chi0 ^ 2) (u : State S) :
    vacuumEnergyFactor g c u 0 = vacuumQuadraticPotential g c u := by
  have hz (a : C3) : c3Line c a 0 = c := by
    funext j
    simp [LeanDirac.c3Line, LeanDirac.c3Add, LeanDirac.c3ScaleReal]
  simp [vacuumEnergyFactor, vacuumQuadraticPotential, hz, hc]

theorem continuous_vacuum_energy_factor [Fintype S] (g : C19Lattice S)
    (c : C3) (u : State S) : Continuous (vacuumEnergyFactor g c u) := by
  unfold vacuumEnergyFactor
  apply Continuous.add _ continuous_const
  apply Continuous.add
  · apply continuous_finsetSum _ (fun i _ => ?_)
    simp only [density_line]
    fun_prop
  · apply continuous_finsetSum _ (fun e _ => ?_)
    unfold density
    simp only [Fin.sum_univ_three, difference, wedge, LeanDirac.c3Line, LeanDirac.c3Add,
      LeanDirac.c3ScaleReal]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    fun_prop

/-- The quadratic coefficient is the actual punctured amplitude limit of
the canonical potential, with no selection of a transverse family. -/
theorem vacuum_quadratic_limit [Fintype S] (g : C19Lattice S)
    (c : C3) (hc : density c = chi0 ^ 2) (u : State S) :
    Tendsto (fun t => potential g (stateLine (vacuum c) u t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (vacuumQuadraticPotential g c u)) := by
  have h : Tendsto (vacuumEnergyFactor g c u) (𝓝[≠] 0)
      (𝓝 (vacuumQuadraticPotential g c u)) := by
    rw [← vacuum_factor_at_zero g c hc u]
    exact ((continuous_vacuum_energy_factor g c u).continuousAt).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0)] with t hn
  have ht : t ≠ 0 := hn
  rw [vacuum_potential_factor g c hc, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)]

/-- The full action on the joint perturbation pulls out one common squared
amplitude. Both time derivatives have the same unit kinetic weight. -/
theorem vacuum_action_factor [Fintype S] (g : C19Lattice S)
    (c : C3) (hc : density c = chi0 ^ 2) (u : State S) (v : Velocity S) (t : ℝ) :
    canonicalAction g (stateLine (vacuum c) u t) (Stage1Native.scaleVelocity t v) =
      t ^ 2 * (kinetic v - vacuumEnergyFactor g c u t) := by
  rw [canonical_action_eq]
  unfold action
  rw [vacuum_potential_factor g c hc]
  simp only [kinetic, Stage1Native.scaleVelocity, Stage1Native.scaleC3Field,
    density_scale, ← Finset.mul_sum]
  ring

/-- The unrestricted quadratic action extracted by the exact factorization. -/
def vacuumQuadraticAction [Fintype S] (g : C19Lattice S)
    (c : C3) (u : State S) (v : Velocity S) : ℝ :=
  kinetic v - vacuumQuadraticPotential g c u

/-- The factored action evaluated at zero amplitude is the displayed
quadratic action, including all χ kinetic and spring terms. -/
theorem vacuum_action_coefficient [Fintype S] (g : C19Lattice S)
    (c : C3) (hc : density c = chi0 ^ 2) (u : State S) (v : Velocity S) :
    kinetic v - vacuumEnergyFactor g c u 0 = vacuumQuadraticAction g c u v := by
  rw [vacuum_factor_at_zero g c hc, vacuumQuadraticAction]

/-- The component parallel to χ lies in the kernel of the area map. -/
theorem wedge_self (c : C3) : wedge c c = 0 := by
  funext j
  fin_cases j <;> simp [wedge] <;> ring

/-- The Hermitian Gram identity for complex three component fields. -/
theorem wedge_density_gram (c a : C3) :
    density (wedge c a) =
      density c * density a - Complex.normSq (∑ j, star (c j) * a j) := by
  simp [density, Fin.sum_univ_three, wedge, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

/-- A multiple of the vacuum orientation and its orthogonal complement
exhaust the Ψ components when the vacuum has nonzero density. -/
theorem vacuum_polarization_split (c a : C3) (hc : density c ≠ 0) :
    ∃ z : ℂ, ∃ b : C3, (∀ j, a j = z * c j + b j) ∧
      (∑ j, star (c j) * b j) = 0 := by
  let z := (∑ j, star (c j) * a j) / (density c : ℂ)
  refine ⟨z, fun j => a j - z * c j, fun j => by dsimp; ring, ?_⟩
  have hnorm : (∑ j, star (c j) * c j) = (density c : ℂ) := by
    unfold density
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    exact Complex.mul_conj (c j)
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hz : (∑ j, star (c j) * (z * c j)) = z * ∑ j, star (c j) * c j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hz, hnorm]
  simp [z, hc]

end
end LeanLorentz
