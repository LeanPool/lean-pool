/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexDynamics.Conjugacy
public import LeanPool.EremenkosConjecture.ComplexDynamics.EquicontinuousIterates

/-! # Equicontinuous Conjugacy -/

@[expose] public section

open Set Filter Function
open scoped Topology Uniformity

namespace ComplexDynamics

/-- Neighbourhood equicontinuity of sphere-valued iterates is preserved by
conjugating a plane map with a homeomorphism. -/
theorem equicontinuousOn_conjugate (H : ℂ ≃ₜ ℂ) (f : ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U)
    (heq : EquicontinuousOn (fun n (z : ℂ) => ((f^[n]) z : RiemannSphere)) U) :
    EquicontinuousOn
      (fun n (z : ℂ) => (((conjugate H f)^[n]) z : RiemannSphere)) (H '' U) := by
  have hco : UniformContinuous H.onePointCongr :=
    CompactSpace.uniformContinuous_of_continuous H.onePointCongr.continuous
  intro x hx V hV
  obtain ⟨z, hz, rfl⟩ := hx
  have hpre : (fun p : RiemannSphere × RiemannSphere =>
      (H.onePointCongr p.1, H.onePointCongr p.2)) ⁻¹' V ∈ 𝓤 RiemannSphere := hco hV
  have hlocal := heq z hz _ hpre
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at hlocal
  have hback : Tendsto H.symm (𝓝 (H z)) (𝓝 z) := by
    simpa only [ContinuousAt, H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H z))
  have hnear : ∀ᶠ w in 𝓝 (H z), ∀ n : ℕ,
      (((f^[n]) z : RiemannSphere), ((f^[n]) (H.symm w) : RiemannSphere)) ∈
        (fun p : RiemannSphere × RiemannSphere =>
          (H.onePointCongr p.1, H.onePointCongr p.2)) ⁻¹' V :=
    hback.eventually hlocal
  filter_upwards [hnear.filter_mono inf_le_left] with w hw n
  have hp := hw n
  change ((H ((f^[n]) z) : RiemannSphere),
      (H ((f^[n]) (H.symm w)) : RiemannSphere)) ∈ V at hp
  simpa only [iterate_conjugate, H.symm_apply_apply] using hp

end ComplexDynamics
