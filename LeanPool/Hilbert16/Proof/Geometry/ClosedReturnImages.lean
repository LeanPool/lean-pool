/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Distinct images of closed first-return paths

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final
sentence of the proof of `thm:host` (line 280); `coord/PROOF_ROUTE.md`, Section 2,
item 5. DAG node: `G12_ClosedReturnImages`.

This is the elementary set argument underlying the source's distinct-orbit conclusion.
The common section is its entire image `ι '' U`. No topology or differential equation
is required for this helper. The actual first-return trajectories and their avoidance
of the section are inputs supplied by the geometric construction.
-/

@[expose] public section

namespace Hilbert16

/-- Closed paths with distinct starting coordinates and no intermediate hit of a common
section have distinct closed-interval images, each meeting the section at its start only.

Source: the distinct-cycle assertion in §2.4, line 280 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, expanded in
`coord/PROOF_ROUTE.md`, Section 2, item 5 and DAG node `G12_ClosedReturnImages`.

Proof: Fix an index `r`. Positivity of `T r` puts zero in `[0, T r]`, so the starting
equation places `ι (p r)` in the path image. Since `p r ∈ U`, it also belongs to
the common section. Conversely, any point of their intersection is `γ r t` for some
`0 ≤ t ≤ T r`. At `t = 0` or `t = T r`, the endpoint equations identify this point
with `ι (p r)`. In every other case `0 < t < T r`, contradicting the assumed
avoidance of the entire section. This proves the singleton intersection formula.

If the images for `r` and `s` coincide, intersecting both with the same section and
using that formula gives equal singletons, hence `ι (p r) = ι (p s)`. Injectivity
of `ι` on `U`, with both coordinate membership hypotheses, gives `p r = p s`.
Injectivity of `p` then gives `r = s`.

The case `M = 0` is vacuous. Return times may differ with the index, and `ι` need
only be injective on `U`. No minimal-period, periodic-extension, nonconstancy or ODE
claim is asserted about these arbitrary maps; the later dynamical bridge supplies
genuine periodic solutions when applying this fact to the host.
-/
theorem closedReturnImages {B : Type*} {M : ℕ}
    (U : Set ℝ) (ι : ℝ → B) (hι : Set.InjOn ι U)
    (p : Fin M → ℝ) (hp : Function.Injective p) (hpU : ∀ r, p r ∈ U)
    (T : Fin M → ℝ) (hT : ∀ r, 0 < T r) (γ : Fin M → ℝ → B)
    (hstart : ∀ r, γ r 0 = ι (p r)) (hend : ∀ r, γ r (T r) = ι (p r))
    (havoid : ∀ r t, t ∈ Set.Ioo 0 (T r) → γ r t ∉ ι '' U) :
    (∀ r, (γ r '' Set.Icc 0 (T r)) ∩ (ι '' U) = {ι (p r)}) ∧
      Function.Injective (fun r ↦ γ r '' Set.Icc 0 (T r)) := by
  have hsection : ∀ r, (γ r '' Set.Icc 0 (T r)) ∩ (ι '' U) = {ι (p r)} := by
    intro r
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      apply Set.mem_singleton_iff.mpr
      by_cases hzero : t = 0
      · simpa only [hzero] using hstart r
      by_cases hendtime : t = T r
      · simpa only [hendtime] using hend r
      exact (havoid r t ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero),
        lt_of_le_of_ne ht.2 hendtime⟩ hz).elim
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨⟨0, ⟨le_rfl, (hT r).le⟩, hstart r⟩, ⟨p r, hpU r, rfl⟩⟩
  refine ⟨hsection, ?_⟩
  intro r s hrs
  apply hp
  apply hι (hpU r) (hpU s)
  apply Set.singleton_injective
  calc
    {ι (p r)} = (γ r '' Set.Icc 0 (T r)) ∩ (ι '' U) := (hsection r).symm
    _ = (γ s '' Set.Icc 0 (T s)) ∩ (ι '' U) := congrArg (· ∩ (ι '' U)) hrs
    _ = {ι (p s)} := hsection s

end Hilbert16
