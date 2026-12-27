/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Measured cold fronts: interval propagation, sign
decisiveness, precision thresholds, attenuation
identifiability, and joint two-front falsification

Candidate model only. Bounce is predicted, not
measured. Published density and temperature errors
for A3667 (Vikhlinin, Markevitch & Murray 2001) and
RXCJ0352.9+1941 (Sonkamble et al. 2024, spectral
errors 90 percent confidence) are propagated as hard
boxes, not posteriors, through the declared impedance
law `R = (z - 1) / (z + 1)`, `z = c * q`. The C19
lattice foundation behind the declared law is
Greg D. Partin's construction (c19-core); no
derivation of the law from C19 dynamics is claimed.

Modules: `Basic` (readout, sign, sensitivity,
inversion, temperature-ratio propagation),
`Intervals` (exact product and bounce images, error
propagation with cross term, tight published boxes),
`SignDecisiveness` (exact iff criteria, box
trichotomy, interior witnesses), `Precision` (exact
relative-half-width and allocation thresholds),
`Attenuation` (declared load model, degeneracy,
exact attenuated image, the 57/100 threshold), and
`Falsification` (joint ordering, exact joint
rectangle, kill criteria, capstone).
-/
