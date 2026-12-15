/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactWindow

/-! Compact embedding of the actual anisotropic oscillator form in Pass B. -/

@[expose] public section

open MeasureTheory Set
open scoped FourierTransform

namespace C187.PassB

variable {N M : ℕ}

local notation "L²ℝ" => ConfigurationL2 N M
local notation "L²ℂ" => WindowConfigurationL2 N M

private noncomputable def complexState (u : L²ℝ) : L²ℂ :=
  complexifyL2 (Lp.memLp u)

private theorem isometry_complexState : Isometry (complexState (N := N) (M := M)) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : complexState u - complexState v = complexState (u - v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (complexState u) (complexState v), Lp.coeFn_sub u v,
      ae_complexifyL2 (Lp.memLp u), ae_complexifyL2 (Lp.memLp v),
      ae_complexifyL2 (Lp.memLp (u - v))] with x h₁ h₂ hu hv hw
    change complexState u x = (u x : ℂ) at hu
    change complexState v x = (v x : ℂ) at hv
    change complexState (u - v) x = ((u - v) x : ℂ) at hw
    rw [h₁, hw, h₂, Pi.sub_apply, Pi.sub_apply, hu, hv, Complex.ofReal_sub]
  rw [hsub]
  simpa only [complexState, Lp.toLp_coeFn] using norm_complexifyL2 (Lp.memLp (u - v))

/-- For positive trap frequencies, bounded oscillator form energy gives a relatively
compact family of physical states in the real configuration L² space. -/
theorem isCompact_closure_oscillatorGraphEnergy_sublevel
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {B : ℝ} (hB : 0 ≤ B) :
    IsCompact (closure ((fun z : OscillatorGraphSpace N M ↦ z.1) ''
      {z ∈ oscillatorGraph ωx ωy | oscillatorGraphEnergy z ≤ B})) := by
  refine (totallyBounded_closure.2 ?_).isCompact_of_isClosed isClosed_closure
  apply (totallyBounded_image_iff (isometry_complexState (N := N) (M := M)).isUniformInducing).1
  rw [Set.image_image]
  let A : Set (OscillatorGraphSpace N M) :=
    {z ∈ oscillatorGraph ωx ωy | oscillatorGraphEnergy z ≤ B}
  let F (z : OscillatorGraphSpace N M) := complexState z.1
  change TotallyBounded (F '' A)
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  let m := min ωx ωy
  have hm : 0 < m := lt_min hx hy
  let c := Real.sqrt (2 / m ^ 2 * B) + Real.sqrt ((2 * Real.pi ^ 2)⁻¹ * B)
  have hc : 0 ≤ c := by positivity
  let R := 1 + c / η
  have hR : 0 < R := by positivity
  have hratio : c / R < η := by
    apply (div_lt_iff₀ hR).2
    dsimp [R]
    calc
      c < η + c := by linarith only [hη]
      _ = η * (1 + c / η) := by field_simp
  let G (z : OscillatorGraphSpace N M) := configurationDoubleCutoff R R (F z)
  have hnorm (z : OscillatorGraphSpace N M) (hz : z ∈ A) : ‖F z‖ ≤ Real.sqrt B := by
    have hderiv : 0 ≤ (1 / 2) * ∑ i, ‖z.2.1 i‖ ^ 2 := by positivity
    have h := hz.2
    unfold oscillatorGraphEnergy at h
    have hnorm : ‖complexifyL2 (Lp.memLp z.1)‖ = ‖z.1‖ := by
      simpa only [Lp.toLp_coeFn] using norm_complexifyL2 (Lp.memLp z.1)
    change ‖complexifyL2 (Lp.memLp z.1)‖ ≤ Real.sqrt B
    rw [hnorm]
    exact Real.le_sqrt_of_sq_le (by linarith only [h, hderiv, sq_nonneg ‖z.2.2‖])
  have hG : TotallyBounded (G '' A) := by
    apply (isCompact_closure_configurationDoubleCutoff (N := N) (M := M) R R
      (Real.sqrt B)).totallyBounded.subset
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure ⟨F z, hnorm z hz, rfl⟩
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hG η hη
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hErr := physical_doubleCutoff_error hz.1 hx hy hR hR hB hz.2
  have hPos : 2 / (m ^ 2 * R ^ 2) * B = (2 / m ^ 2 * B) / R ^ 2 := by
    field_simp [hm.ne', hR.ne']
  have hFreq : (2 * Real.pi ^ 2 * R ^ 2)⁻¹ * B = ((2 * Real.pi ^ 2)⁻¹ * B) / R ^ 2 := by
    field_simp [Real.pi_ne_zero, hR.ne']
  change ‖F z - G z‖ ≤ Real.sqrt (2 / (m ^ 2 * R ^ 2) * B) +
    Real.sqrt ((2 * Real.pi ^ 2 * R ^ 2)⁻¹ * B) at hErr
  rw [hPos, hFreq, Real.sqrt_div (by positivity : 0 ≤ 2 / m ^ 2 * B),
    Real.sqrt_div (by positivity : 0 ≤ (2 * Real.pi ^ 2)⁻¹ * B),
    Real.sqrt_sq_eq_abs, abs_of_pos hR, ← add_div] at hErr
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hcover ⟨z, hz, rfl⟩)
  refine mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball.mpr ?_⟩
  have hzG : dist (F z) (G z) < η := by
    rw [dist_eq_norm]
    exact hErr.trans_lt hratio
  exact (dist_triangle _ (G z) _).trans_lt (by
    have hza' := Metric.mem_ball.mp hza
    dsimp [η] at hzG hza'
    linarith)


end C187.PassB

end
