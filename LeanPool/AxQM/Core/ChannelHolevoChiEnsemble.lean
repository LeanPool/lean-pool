/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/- Lean Pool ported this file to its pinned dependencies and module paths. -/

module

public import LeanPool.AxQM.Core.ChannelHolevoChi

/-!
# A near-optimal input ensemble for the channel Holevo χ (N&C Theorem 12.8, achievability)

The random-coding (achievability) half of the Holevo–Schumacher–Westmoreland theorem (Nielsen &
Chuang, Theorem 12.8, Box 12.5) begins by fixing an input ensemble `{pₐ, ρₐ}` whose output-ensemble
Holevo χ, `χ({pₐ, E(ρₐ)})`, is *close to* the channel Holevo χ quantity `χ(E)` — indeed strictly
above the target rate `R`.  This is the entry point of the whole argument: Alice's codebook draws
its letters i.i.d. from this ensemble, and the error estimate of eqs. (12.72)–(12.83) then shows
that any rate below `χ({pₐ, E(ρₐ)})` (hence below `χ(E)`) is achievable.

This file extends that existence step to arbitrary state maps. It uses the supremum of
output-ensemble values, each computed using the mixture of the outputs. For a quantum
channel, `holevoChi_comp_eq_of_isChannel` identifies each of these values with the
per-ensemble expression in equation (12.71), which applies the channel to the input mixture.

## Main result

* `AxQM.exists_holevoChi_comp_gt_of_lt_channelHolevoChi` — for any rate `R < χ(E)`, there
  is a *finite input ensemble* `{pₐ, ρₐ}` (indexed by `Fin m`) whose output-ensemble Holevo χ
  strictly exceeds `R`:  `R < χ({pₐ, E(ρₐ)})`.

  The one-state ensemble contributes `0` to `channelHolevoChiSet E`, using the hypothesis
  `[Nonempty (State S)]`. Since `χ(E)` is the supremum of this nonempty set, some member
  exceeds `R` (`exists_lt_of_lt_csSup`).

## References

* [Nielsen and Chuang, *Quantum Computation and Quantum Information*][nielsen_chuang_2010],
  Theorem 12.8, Box 12.5.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace AxQM

variable {S : QSystem}

/-- For a state map `E`, any rate below `channelHolevoChi E` is exceeded by the Holevo χ
of the output of some finite input ensemble. This extends the opening step of Nielsen &
Chuang, Box 12.5, using the supremum of output-ensemble values. When `IsChannel E` holds,
`holevoChi_comp_eq_of_isChannel` gives the per-ensemble expression in equation (12.71). -/
theorem exists_holevoChi_comp_gt_of_lt_channelHolevoChi [Nonempty (State S)]
    (E : State S → State S) {R : ℝ} (hR : R < channelHolevoChi E) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ρ : Fin m → State S),
      R < State.holevoChi p hp hsum (fun i => E (ρ i)) := by
  -- `R` is below the supremum `χ(E) = sSup (channelHolevoChiSet E)` of the nonempty set of
  -- output-ensemble χ values, so some member exceeds it.
  obtain ⟨x, hxmem, hxR⟩ := exists_lt_of_lt_csSup (channelHolevoChiSet_nonempty E) hR
  obtain ⟨m, p, hp, hsum, ρ, rfl⟩ := hxmem
  exact ⟨m, p, hp, hsum, ρ, hxR⟩

end AxQM
