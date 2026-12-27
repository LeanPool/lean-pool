/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# DesiProtocol

Candidate model only. Claims only what Lean proves.

Pre-registered fit protocol for a declared two-frequency DESI
oscillation fit: unrounded period pinning requirements, dataset
split decision rules, penalty selection protocol, blinded epoch
holdout, and the combined decide-or-abstain rule. Distinct from
`DesiOscillation`, which covers the readout itself (beat,
chi-squared drift, identifiability, falsification bands); no
readout result is restated here.

Headline fence: on the declared record, periods reported at one
decimal cannot certify a hundredth-of-a-Gyr pin, the pinning
gate is unknown, and the protocol abstains. Acceptance requires
all four gates to pass; any failure rejects; abstention is
neither. Declared fit values are chosen-fit inputs, not derived;
no DESI data are entered and no claim is made that the
oscillation is real.

Entry point: `LeanPool.DesiProtocol.Imports`.
-/
