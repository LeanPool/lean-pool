/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.MeasuredColdFront
public import LeanPool.CoupledWaveReflection.Attainment

/-!
# Cold-front evolution as a specialization of coupled wave reflection

Candidate model only. Claims only what Lean proves.
Bounce is predicted, not measured.

This project does not re-implement two-medium dynamics.
It specializes `CoupledWaveReflection` at left impedance
`1` and right impedance `c * q`, and reuses the landed
`BounceInterface` cold-front intervals. Here `c` is the
density contrast (dense over light) and `q` is a declared
rational factor. Under the acoustic interpretation
`Z = rho * v`, the factor multiplying the density
contrast is the speed ratio `v_dense / v_light`; with
the further ideal-gas reading `v` proportional to
`sqrt T` at fixed composition, `q ^ 2` is the dense to
light temperature ratio. Lean carries the rational `q`
explicitly and uses `q ^ 2 = T_dense / T_light` only as
a stated hypothesis where temperatures enter.

Discrete assumption, stated separately from physical
speeds: propagation in the coupled model takes equal
one-site steps in the lattice coordinates on both
half-chains, one index step per time step. That is not
a claim of equal physical wave speeds. An acoustic
reading with `q ≠ 1` needs side-dependent physical site
spacing (spacing proportional to speed at a common
time step) or an equivalent rescaling; no such physical
realization, continuum limit, or dispersion is claimed.
-/

namespace LeanPool.ColdFrontEvolution

public section

/-- Impedance ratio at unit light-side impedance. -/
@[expose] def impedanceRatio (c q : Rat) : Rat := c * q

/-- Cold-front step: the coupled step at `zL = 1`,
`zR = c * q`. Fields are the coupled fields: `lr`
light incoming, `ll` light outgoing, `rr` dense
outgoing, `rl` dense incoming. -/
@[expose] def frontStep (c q : Rat)
    (s : LeanPool.CoupledWaveReflection.WaveState) :
    LeanPool.CoupledWaveReflection.WaveState :=
  LeanPool.CoupledWaveReflection.step 1 (c * q) s

/-- Cold-front evolution: coupled evolution at
`zL = 1`, `zR = c * q`. -/
@[expose] def frontEvolve (c q : Rat) (t : Nat)
    (s : LeanPool.CoupledWaveReflection.WaveState) :
    LeanPool.CoupledWaveReflection.WaveState :=
  LeanPool.CoupledWaveReflection.evolve 1 (c * q) t s

/-- Inverse cold-front evolution. -/
@[expose] def frontInvEvolve (c q : Rat) (t : Nat)
    (s : LeanPool.CoupledWaveReflection.WaveState) :
    LeanPool.CoupledWaveReflection.WaveState :=
  LeanPool.CoupledWaveReflection.invEvolve 1 (c * q) t s

/-- Outgoing light-side amplitude from incoming light
`a` and incoming dense `d`. -/
@[expose] def frontOutLight (c q a d : Rat) : Rat :=
  LeanPool.CoupledWaveReflection.outL 1 (c * q) a d

/-- Outgoing dense-side amplitude. -/
@[expose] def frontOutDense (c q a d : Rat) : Rat :=
  LeanPool.CoupledWaveReflection.outR 1 (c * q) a d

/-- Reflected amplitude of a unit spike starting at the
front, after one step: the evolved ratio whose sign and
windows the measured layer states. -/
@[expose] def evolvedRatio (c q : Rat) : Rat :=
  (frontEvolve c q 1
    (LeanPool.CoupledWaveReflection.spikeState 1 0)).ll 0

/-- The evolved ratio is the landed BounceInterface
coefficient at impedance ratio `c * q`. -/
theorem evolvedRatio_eq (c q : Rat) :
    evolvedRatio c q
      = LeanPool.BounceInterface.rFromZRatio (c * q) := by
  change ((c * q - 1) * 1 + 2 * 1 * 0) / (1 + c * q)
      = (c * q - 1) / (c * q + 1)
  grind

/-- The evolved ratio is the coupled reflection
coefficient at `zL = 1`, `zR = c * q`. -/
theorem evolvedRatio_eq_refl (c q : Rat) :
    evolvedRatio c q
      = LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) := by
  change ((c * q - 1) * 1 + 2 * 1 * 0) / (1 + c * q)
      = (c * q - 1) / (c * q + 1)
  grind

/-- **Main: specialization and acoustic impedance.**
At `Z = rho * v` the impedance ratio is the density
contrast times the speed ratio; the front outputs are
the coupled outputs at `zL = 1`, `zR = c * q`, and the
evolved unit-packet ratio is the BounceInterface
coefficient. The rational model is explicit throughout. -/
theorem specialization_impedance :
    ∀ (rhoL rhoD vL vD c q a d : Rat),
      rhoL ≠ 0 → vL ≠ 0 → c = rhoD / rhoL → q = vD / vL →
      (rhoD * vD) / (rhoL * vL) = c * q
        ∧ frontOutLight c q a d
            = ((c * q - 1) * a + 2 * d) / (1 + c * q)
        ∧ frontOutDense c q a d
            = (2 * (c * q) * a + (1 - c * q) * d) / (1 + c * q)
        ∧ evolvedRatio c q
            = LeanPool.BounceInterface.rFromZRatio (c * q) := by
  intro rhoL rhoD vL vD c q a d hrho hv hc hq
  refine ⟨?_, ?_, ?_, evolvedRatio_eq c q⟩
  · rw [hc, hq]; grind
  · unfold frontOutLight
      LeanPool.CoupledWaveReflection.outL
    grind
  · unfold frontOutDense
      LeanPool.CoupledWaveReflection.outR
    grind

end

end LeanPool.ColdFrontEvolution
