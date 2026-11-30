/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Regularity of injective integral curves, used for the source connections of §2.3.
DAG node G05_InjectiveOrbitRegular. -/

@[expose] public section

open Set Filter
open scoped Topology
namespace Hilbert16

/-- An injective complete orbit of a C¹ autonomous field never meets an equilibrium.
Source: local ODE uniqueness (Mathlib's `ODE_solution_unique_of_eventually`), applied
to the complete connections in §2.3, lines 232–250. If the field vanished at an orbit
point, the constant curve through that point would solve the same initial-value problem.
A local Lipschitz bound gives equality on a time neighborhood, contradicting injectivity. -/
theorem injectiveOrbit_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (hV : ContDiff ℝ 1 V) (γ : ℝ → E)
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hinj : Function.Injective γ) :
    ∀ t, V (γ t) ≠ 0 := by
  intro t hzero
  obtain ⟨K, B, hB, hLip⟩ := (hV.contDiffAt (x := γ t)).exists_lipschitzOnWith
  have hmem : ∀ᶠ u in 𝓝 t, γ u ∈ B := (hγ t).continuousAt hB
  have heq : γ =ᶠ[𝓝 t] (fun _ ↦ γ t) :=
    ODE_solution_unique_of_eventually (v := fun _ ↦ V) (s := fun _ ↦ B)
      (Eventually.of_forall (fun _ ↦ hLip))
      (hmem.mono (fun u hu ↦ ⟨hγ u, hu⟩))
      (Eventually.of_forall (fun u ↦ ⟨by simpa [hzero] using hasDerivAt_const u (γ t),
        mem_of_mem_nhds hB⟩)) rfl
  have heq' := heq.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  obtain ⟨u, hu, hne⟩ := (heq'.and self_mem_nhdsWithin).exists
  exact hne (hinj hu)

end Hilbert16
