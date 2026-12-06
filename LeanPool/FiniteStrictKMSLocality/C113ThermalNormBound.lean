/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalDynamics
public import LeanPool.FiniteStrictKMSLocality.C113ThermalWeight
public import LeanPool.FiniteStrictKMSLocality.C113EnergyWidth

/-!
Source DRE13 §2 Theorem A, equations (6) and (7), in the diagonal energy
representation. The proof joins the actual exponential Bochner integral,
actual real-time derivative and unitary norm estimate, and genuine scalar
weighted-integral estimate. The norm throughout is the L2 operator norm.
The thermal-integral technique is established prior art, credited to
Ding–Li–Lin [S2] by the supplied source. No novelty claim is made here.
An arbitrary Hermitian Hamiltonian still needs a proved unitary change of basis.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology
namespace C113.ThermalNormBound
noncomputable section
open C113.ThermalMatrix C113.ThermalDynamics C113.ThermalScalar
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exactly the source's two-branch bound. -/
def g (z : ℝ) : ℝ := min (z / 8) ((1 + Real.log (1 + z / Real.pi)) / Real.pi)

@[simp] theorem g_zero : g 0 = 0 := by
  simp [g, Real.pi_pos.le]

theorem g_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ g z := by
  apply le_min
  · positivity
  · apply div_nonneg _ Real.pi_pos.le
    have hl : 0 ≤ Real.log (1 + z / Real.pi) :=
      Real.log_nonneg (by linarith [div_nonneg hz Real.pi_pos.le])
    linarith

theorem g_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g x ≤ g y := by
  apply min_le_min
  · exact div_le_div_of_nonneg_right hxy (by norm_num)
  · apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    have hl : Real.log (1 + x / Real.pi) ≤ Real.log (1 + y / Real.pi) :=
      Real.log_le_log (by positivity : 0 < 1 + x / Real.pi)
        (by linarith [div_le_div_of_nonneg_right hxy Real.pi_pos.le])
    linarith

/-- Algebraic normalization of the source difference majorant. -/
lemma normalized_difference_majorant {β a b t : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    (Real.sinh (2 * Real.pi * t / β))⁻¹ * min (2 * a) (2 * t * b) =
      (2 * a) * weight (β * b / a) ((2 * Real.pi / β) * t) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have he : β * b / a * ((2 * Real.pi / β) * t) / (2 * Real.pi) = t * b / a := by
    field_simp [hβ.ne', ha.ne', hπ]
  unfold weight
  rw [he, ← mul_div_assoc, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * a)]
  have hm : (2 * a) * (t * b / a) = 2 * t * b := by
    field_simp [ha.ne']
  rw [mul_one, hm]
  rw [show 2 * Real.pi * t / β = (2 * Real.pi / β) * t by ring]
  simp only [div_eq_mul_inv]
  ring

/-- Genuine integrability after the positive change of variables y=2πt/β. -/
lemma integrableOn_scaled_weight {β z : ℝ} (hβ : 0 < β) (hz : 0 ≤ z) :
    IntegrableOn (fun t : ℝ ↦ weight z ((2 * Real.pi / β) * t)) (Ioi 0) := by
  have hc : 0 < 2 * Real.pi / β := by positivity
  apply (integrableOn_Ioi_comp_mul_left_iff (weight z) 0 hc).mpr
  simpa using integrableOn_weight hz

lemma integral_scaled_weight {β z : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ in Ioi 0, weight z ((2 * Real.pi / β) * t)) =
      (β / (2 * Real.pi)) * weightedIntegral z := by
  have hc : 0 < 2 * Real.pi / β := by positivity
  simpa [weightedIntegral, smul_eq_mul, inv_div] using
    integral_comp_mul_left_Ioi (weight z) 0 hc

/-- Source Eq. (10), derived from the actual matrix integral and Eq. (9). -/
theorem norm_thermalCompletion_le_weightedIntegral {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (A : Matrix n n ℂ) (hA : A ≠ 0) :
    ‖C113.thermalCompletion (C113.gibbsMass β E) A‖ ≤
      ‖A‖ * (weightedIntegral (β * ‖commutator E A‖ / ‖A‖) / Real.pi) := by
  let z := β * ‖commutator E A‖ / ‖A‖
  have ha : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hsc := integrableOn_scaled_weight hβ hz
  have hmajor : IntegrableOn (fun t : ℝ ↦ (2 * ‖A‖) *
      weight z ((2 * Real.pi / β) * t)) (Ioi 0) := hsc.const_mul _
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖integrand β E A t‖ ≤
      (2 * ‖A‖) * weight z ((2 * Real.pi / β) * t) := by
    intro t ht
    have htpos : 0 < t := ht
    have hs : 0 < Real.sinh (2 * Real.pi * t / β) := by
      apply Real.sinh_pos_iff.mpr
      positivity
    rw [integrand, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    calc
      (Real.sinh (2 * Real.pi * t / β))⁻¹ * ‖tau E t A - tau E (-t) A‖ ≤
          (Real.sinh (2 * Real.pi * t / β))⁻¹ *
            min (2 * ‖A‖) (2 * t * ‖commutator E A‖) :=
        mul_le_mul_of_nonneg_left (norm_tau_difference_le_min E A ht.le)
          (inv_nonneg.mpr hs.le)
      _ = _ := normalized_difference_majorant hβ ha
  have hint : (∫ t : ℝ in Ioi 0, ‖integrand β E A t‖) ≤
      ∫ t : ℝ in Ioi 0, (2 * ‖A‖) * weight z ((2 * Real.pi / β) * t) :=
    integral_mono_ae (integrableOn_norm_integrand hβ E A) hmajor
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [thermalCompletion_eq_integral hβ E A, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / β)]
  calc
    (1 / β) * ‖∫ t : ℝ in Ioi 0, integrand β E A t‖ ≤
        (1 / β) * (∫ t : ℝ in Ioi 0, ‖integrand β E A t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / β) * (∫ t : ℝ in Ioi 0,
        (2 * ‖A‖) * weight z ((2 * Real.pi / β) * t)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ‖A‖ * (weightedIntegral z / Real.pi) := by
      rw [integral_const_mul, integral_scaled_weight hβ]
      field_simp [hβ.ne', Real.pi_ne_zero]

/-- Source Theorem A Eq. (7), with the exact two branches and actual commutator. -/
theorem thermalCompletion_commutator_bound {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (A : Matrix n n ℂ) (hA : A ≠ 0) :
    ‖C113.thermalCompletion (C113.gibbsMass β E) A‖ ≤
      ‖A‖ * g (β * ‖commutator E A‖ / ‖A‖) := by
  calc
    _ ≤ ‖A‖ * (weightedIntegral (β * ‖commutator E A‖ / ‖A‖) / Real.pi) :=
      norm_thermalCompletion_le_weightedIntegral hβ E A hA
    _ ≤ _ := mul_le_mul_of_nonneg_left (weightedIntegral_bound (by positivity)) (norm_nonneg A)

/-- The source commutator bound with the actual Hamiltonian and both branches
expanded in the statement. No analytic or dynamics estimate is a hypothesis. -/
theorem actual_diagonal_commutator_bound {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (A : Matrix n n ℂ) (hA : A ≠ 0) :
    ‖C113.thermalCompletion (C113.gibbsMass β E) A‖ ≤ ‖A‖ *
      min ((β * ‖C113.diagonalHamiltonian E * A - A * C113.diagonalHamiltonian E‖ / ‖A‖) / 8)
        ((1 + Real.log (1 +
          (β * ‖C113.diagonalHamiltonian E * A - A * C113.diagonalHamiltonian E‖ / ‖A‖) /
            Real.pi)) / Real.pi) :=
  thermalCompletion_commutator_bound hβ E A hA

omit [Fintype n] [DecidableEq n] in
@[simp] theorem thermalCompletion_zero (β : ℝ) (E : n → ℝ) :
    C113.thermalCompletion (C113.gibbsMass β E) (0 : Matrix n n ℂ) = 0 := by
  ext i j
  simp [C113.thermalCompletion]

/-- The zero-commutator case of source Theorem A is an actual vanishing result. -/
theorem thermalCompletion_eq_zero_of_commutator_eq_zero {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (A : Matrix n n ℂ) (hcomm : commutator E A = 0) :
    C113.thermalCompletion (C113.gibbsMass β E) A = 0 := by
  by_cases hA : A = 0
  · subst A
    exact thermalCompletion_zero β E
  · apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa [hcomm] using thermalCompletion_commutator_bound hβ E A hA

/-- Source Eq. (6) for any explicit containing energy interval. -/
theorem thermalCompletion_energy_range_bound {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hE : ∀ i, lo ≤ E i ∧ E i ≤ hi) (A : Matrix n n ℂ) :
    ‖C113.thermalCompletion (C113.gibbsMass β E) A‖ ≤ g (β * (hi - lo)) * ‖A‖ := by
  by_cases hA : A = 0
  · subst A
    simp
  have ha : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hc : ‖commutator E A‖ ≤ (hi - lo) * ‖A‖ :=
    C113.EnergyWidth.commutator_energy_range E lo hi hlh hE A
  have hz : β * ‖commutator E A‖ / ‖A‖ ≤ β * (hi - lo) := by
    apply (div_le_iff₀ ha).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc hβ.le]
  calc
    _ ≤ ‖A‖ * g (β * ‖commutator E A‖ / ‖A‖) :=
      thermalCompletion_commutator_bound hβ E A hA
    _ ≤ ‖A‖ * g (β * (hi - lo)) :=
      mul_le_mul_of_nonneg_left (g_mono (by positivity) hz) (norm_nonneg A)
    _ = _ := mul_comm _ _

section ExactWidth
variable [Nonempty n]

/-- Minimum and maximum of the actual finite diagonal energies. -/
def energyMin (E : n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty E
/-- The greatest energy in the nonempty finite spectrum. -/
def energyMax (E : n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty E
/-- The difference between the greatest and least energies. -/
def energyWidth (E : n → ℝ) : ℝ := energyMax E - energyMin E

omit [DecidableEq n] in
theorem energyMin_le (E : n → ℝ) (i : n) : energyMin E ≤ E i :=
  Finset.inf'_le E (Finset.mem_univ i)

omit [DecidableEq n] in
theorem le_energyMax (E : n → ℝ) (i : n) : E i ≤ energyMax E :=
  Finset.le_sup' E (Finset.mem_univ i)

omit [DecidableEq n] in
theorem energyMin_le_energyMax (E : n → ℝ) : energyMin E ≤ energyMax E := by
  let i : n := Classical.arbitrary n
  exact (energyMin_le E i).trans (le_energyMax E i)

/-- Source Theorem A Eq. (6) with W=Emax−Emin, for the actual finite diagonal
energies. The input may be any complex matrix, strengthening the source's
Hermitian-input instance. -/
theorem thermalCompletion_energy_width_bound {β : ℝ} (hβ : 0 < β)
    (E : n → ℝ) (A : Matrix n n ℂ) :
    ‖C113.thermalCompletion (C113.gibbsMass β E) A‖ ≤ g (β * energyWidth E) * ‖A‖ := by
  exact thermalCompletion_energy_range_bound hβ E (energyMin E) (energyMax E)
    (energyMin_le_energyMax E) (fun i ↦ ⟨energyMin_le E i, le_energyMax E i⟩) A
end ExactWidth

end
end C113.ThermalNormBound
