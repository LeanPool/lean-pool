/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanRydbergDerivation at commit
43ee3b4df6feef57f2120c750ff0efa488d309aa.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19RydbergBinding.RadialLivePreparation
public import TauCeti.Analysis.SpecialFunctions.Coulomb.BoundState

/-! Exact comparison of the native reduced radial reference profiles with
the independently formalized dimensionless Coulomb 1s and 2s profiles.
The live limits are inherited from the same quiet native history, not
from the Coulomb ODE or separate preparations. -/

@[expose] public section

namespace Rydberg.Radial

noncomputable section

/-- The distinct admissible native pair forces the reference parameters. -/
theorem admissible_distinct_parameters {a g k₀ k₁ b : ℝ}
    (ha : 0 < a) (m₀ : Admissible a g k₀ 0)
    (m₁ : Admissible a g k₁ b) (h : k₁ < k₀) :
    k₀ = g / (2 * a) ∧ k₀ = 2 * k₁ ∧ b = -k₁ := by
  have e₀ := (eigenmode_iff a g k₀ 0).mp m₀.2.1
  have e₁ := (eigenmode_iff a g k₁ b).mp m₁.2.1
  have z₀ : 2 * a * k₀ = g := by simpa using e₀.1
  have hb : b ≠ 0 := by
    intro hz
    have z₁ : 2 * a * k₁ = g := by simpa [hz] using e₁.1
    have hp : 0 < 2 * a * (k₀ - k₁) := mul_pos (by positivity) (sub_pos.mpr h)
    nlinarith only [z₀,z₁,hp]
  have z₁ : 4 * a * k₁ = g := sub_eq_zero.mp ((mul_eq_zero.mp e₁.2).resolve_left hb)
  have lhs : k₀ = g / (2 * a) := (eq_div_iff (by positivity : 2 * a ≠ 0)).2
    (by linear_combination z₀)
  have rel : k₀ = 2 * k₁ := by
    apply (mul_left_cancel₀ (ne_of_gt ha))
    nlinarith only [z₀,z₁]
  refine ⟨lhs, rel, ?_⟩
  apply (mul_left_cancel₀ (ne_of_gt ha))
  nlinarith only [e₁.1,z₁]

/-- The exact same dimensionless radius is used for both profiles. -/
theorem coulomb_one_profile (k r : ℝ) :
    2 * k * mode k 0 r = TauCeti.hydrogenRadial 1 0 (k * r) := by
  rw [TauCeti.hydrogenRadial_one_zero, mode]
  rw [show -(k * r) = -k * r by ring]
  ring

theorem coulomb_two_profile (k₀ k₁ b r : ℝ)
    (h : k₀ = 2 * k₁) (hb : b = -k₁) :
    -k₀ * mode k₁ b r = Real.sqrt 2 * TauCeti.hydrogenRadial 2 0 (k₀ * r) := by
  rw [TauCeti.hydrogenRadial_two_zero, mode, h, hb]
  rw [show -(2 * k₁ * r) / 2 = -k₁ * r by ring]
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [hs]
  ring

/-- The two independent Coulomb ODEs with dimensionless energies −1 and −1/4. -/
theorem coulomb_dimensionless_equations (r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (TauCeti.hydrogenRadial 1 0)) r =
      -(-1 + 2 / r) * TauCeti.hydrogenRadial 1 0 r ∧
    deriv (deriv (TauCeti.hydrogenRadial 2 0)) r =
      -(-1 / 4 + 2 / r) * TauCeti.hydrogenRadial 2 0 r := by
  constructor
  · have hh := TauCeti.hydrogenRadial_equation (n := 1) (ℓ := 0) (by decide) hr
    norm_num at hh ⊢
    exact hh
  · have hh := TauCeti.hydrogenRadial_equation (n := 2) (ℓ := 0) (by decide) hr
    norm_num at hh ⊢
    exact hh

end
end Rydberg.Radial

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped Topology ComplexConjugate BigOperators
noncomputable section

/-- Both actual prepared live frequencies converge to the negative
dimensionless Coulomb energies with one common native scale; their
reference profiles agree under a common radius dilation up to nonzero
constant factors. This is neither a physical hydrogen-atom derivation nor
an assertion of self-binding or a fixed-source lattice eigenstate. -/
theorem quiet_point_source_coulomb_profiles (T : ℝ) (hT : 0 < T) :
    ∃ (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n)) (N : ℕ → ℕ) (k₀ k₁ b : ℝ)
      (m₀ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0)
      (m₁ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b)
      (fine₀ : ∀ n, k₀ * s n ≤ 1 / 2) (fine₁ : ∀ n, k₁ * s n ≤ 1 / 2),
      let f₀ := fun n => fullRadialLiveFrequency (bg n) k₀ 0 m₀.1 (fine₀ n) (N n)
      let f₁ := fun n => fullRadialLiveFrequency (bg n) k₁ b m₁.1 (fine₁ n) (N n)
      Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T) ∧ k₁ < k₀ ∧
      Tendsto f₀ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))) ∧
      Tendsto f₁ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2))) ∧
      Tendsto (fun n => f₁ n / f₀ n) atTop (𝓝 (1 / 4)) ∧
      k₀ = (38 / (4 * Real.pi)) / (2 * 12) ∧
      k₀ = 2 * k₁ ∧ b = -k₁ ∧
      (∀ r, 2 * k₀ * Radial.mode k₀ 0 r = TauCeti.hydrogenRadial 1 0 (k₀ * r)) ∧
      (∀ r, -k₀ * Radial.mode k₁ b r =
        Real.sqrt 2 * TauCeti.hydrogenRadial 2 0 (k₀ * r)) ∧
      Tendsto f₀ atTop (𝓝 (-(-1 : ℝ) * (12 * k₀ ^ 2 / (361 * Real.sqrt 3)))) ∧
      Tendsto f₁ atTop (𝓝 (-(-1 / 4 : ℝ) * (12 * k₀ ^ 2 / (361 * Real.sqrt 3)))) := by
  obtain ⟨s,bg,N,k₀,k₁,b,m₀,m₁,fine₀,fine₁,mesh,elapsed,distinct,l₀,l₁,ratio⟩ :=
    quiet_point_source_live_binding T hT
  obtain ⟨param,rel,hb⟩ := Radial.admissible_distinct_parameters
    (by norm_num : (0 : ℝ) < 12) m₀ m₁ distinct
  refine ⟨s,bg,N,k₀,k₁,b,m₀,m₁,fine₀,fine₁,mesh,elapsed,distinct,l₀,l₁,ratio,
    param,rel,hb,Radial.coulomb_one_profile k₀,
    fun r => Radial.coulomb_two_profile k₀ k₁ b r rel hb,?_,?_⟩
  · convert l₀ using 1
    ring_nf
  · convert l₁ using 1
    rw [rel]
    ring_nf

end
end Rydberg.Quiet
