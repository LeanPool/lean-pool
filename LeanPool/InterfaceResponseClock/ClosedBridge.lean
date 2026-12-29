/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Bridge

/-!
# ClosedBridge: clock merger with the genuine closed packages

Candidate model only. Exact formulas of the closed / held
packages as hypotheses, no result imported, no number added
beyond their own stated windows:

* `SigmaGeometry` (held): geometry fixes a dimensionless
  candidate `xi`; a length needs an unknown scale `a`,
  `sigma = a * xi`. Clock adds `sigma = c * tau`.
* `ColdFrontEvolution` (held): measured evolved-ratio windows
  A3667 `(36/100, 57/100)` sign-decisive positive, RXCJ0352
  `(-7/100, 11/100)` sign undetermined. Clock attenuation
  `(1 + x) * rEff = R`, `x = w * tau > 0`.
* `StefanFrontInterface` (open, changes requested): front step
  width `q / L` per step; front speed `v` crossing width
  `sigma` in time `T`, `sigma = v * T`.
* `PreparedMeanField` (closed unmerged): deviation multiplier
  `1 - t` per step, contraction on `0 < t < 1`, finite arrival
  at `t = 1`, reflection at `t = 2`. Discrete clock bridge:
  implicit-Euler multiplier `tau / (tau + dt)`.

Merger content: each closed package was missing exactly the
identification the clock supplies, and each now makes a
falsifiable prediction it could not make alone. Nothing here
derives `sigma`, `c`, or `tau`, and nothing is measured.
Provenance: Joseph Bolle directed, designed, selected, and
reviewed; Kai, an AI, wrote most of the Lean proofs.
Greg D. Partin's C19 sector credited distinctly, not coauthor.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-- SigmaGeometry + clock over-determination: geometry route
`sigma = a * xi` and clock route `sigma = c * tau` force
`a * xi = c * tau`. Dimensionless geometry alone cannot fix a
length: scaling `a` scales `sigma` at fixed `xi`. -/
theorem geometry_clock_overdetermine {sigma a xi c tau : Rat}
    (hgeo : sigma = a * xi) (hclock : sigma = c * tau) :
    a * xi = c * tau := by rw [← hgeo, hclock]

/-- ColdFront sign preservation: clock attenuation at positive
load never flips a measured sign. A3667 stays positive. -/
theorem coldfront_sign_preserved {x R rEff : Rat} (hx : 0 < x)
    (h : (1 + x) * rEff = R) (hR : 0 < R) : 0 < rEff := by
  by_cases hlt : 0 < rEff
  · exact hlt
  · have hle : rEff ≤ 0 := by grind
    have hprod : 0 ≤ (1 + x) * (-rEff) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

/-- ColdFront ordering preservation: two fronts under a common
clock keep their sharp ordering; attenuation cannot swap
A3667 above RXCJ0352. -/
theorem coldfront_order_preserved {x RA RX rA rX : Rat}
    (hx : 0 < x) (hA : (1 + x) * rA = RA)
    (hX : (1 + x) * rX = RX) (hord : RX < RA) : rX < rA := by
  by_cases hlt : rX < rA
  · exact hlt
  · have hle : rA ≤ rX := by grind
    have hprod : (1 + x) * rA ≤ (1 + x) * rX :=
      Rat.mul_le_mul_of_nonneg_left hle (by grind)
    grind

/-- ColdFront A3667 window under clock: attenuated ratio stays
positive and below the sharp upper window `57 / 100`, and the
load is identified by the ratio of sharp to effective. -/
theorem coldfront_a3667_clock {x R rEff : Rat} (hx : 0 < x)
    (h : (1 + x) * rEff = R) (hlo : 36 / 100 < R)
    (hhi : R < 57 / 100) :
    0 < rEff ∧ rEff < 57 / 100 ∧ x * rEff = R - rEff := by
  have hpos : 0 < rEff :=
    coldfront_sign_preserved hx h (by grind)
  have h3 : x * rEff > 0 := Rat.mul_pos hx hpos
  refine ⟨hpos, by grind, by grind⟩

/-- ColdFront RXCJ0352 honesty: sign-undetermined sharp window
stays sign-undetermined under clock; attenuation cannot
manufacture a sign the data do not have. -/
theorem coldfront_rxcj_clock {x R rEff : Rat} (hx : 0 < x)
    (h : (1 + x) * rEff = R) (hlo : -7 / 100 < R)
    (hhi : R < 11 / 100) :
    -7 / 100 < rEff ∧ rEff < 11 / 100 := by
  by_cases hpos : 0 ≤ rEff
  · have h3 : x * rEff ≥ 0 :=
      Rat.mul_nonneg (by grind) hpos
    constructor <;> grind
  · have hneg : rEff < 0 := by grind
    have h3 : 0 < x * (-rEff) :=
      Rat.mul_pos hx (by grind)
    constructor <;> grind

/-- Stefan front clock: front crossing width `sigma` at speed
`v` in time `T` plus clock `sigma = c * tau` force
`v * T = c * tau`; front speed equal to carrier forces the
crossing time to be exactly the clock `T = tau`, falsifiable. -/
theorem stefan_front_clock {sigma v T c tau : Rat}
    (hfront : sigma = v * T) (hclock : sigma = c * tau)
    (hv : v = c) (hc : c ≠ 0) : T = tau := by
  have h : c * T = c * tau := by
    calc c * T = v * T := by rw [hv]
    _ = sigma := hfront.symm
    _ = c * tau := hclock
  have h2 : T * c = tau * c := by grind
  exact eq_of_mul_eq_mul_right_clock hc h2

/-- Stefan step identification: step width `q / L` per unit
step is a speed; if it equals the carrier, heat over latent
heat is pinned by `q = c * L`, no free rate remains. -/
theorem stefan_step_carrier {q L c : Rat} (hL : L ≠ 0)
    (h : q / L = c) : q = c * L := by
  rw [← h]; grind

/-- MeanField discrete clock: implicit-Euler rate
`(tau + dt) * t = dt` with positive clock and step forces
contraction regime `0 < t < 1`, exactly PreparedMeanField's
admissible band. Discrete relaxation is the clock sampled. -/
theorem meanfield_discrete_clock {tau dt t : Rat}
    (htau : 0 < tau) (hdt : 0 < dt)
    (h : (tau + dt) * t = dt) : 0 < t ∧ t < 1 := by
  constructor
  · by_cases hlt : 0 < t
    · exact hlt
    · have hle : t ≤ 0 := by grind
      have hprod : 0 ≤ (tau + dt) * (-t) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
  · by_cases hlt : t < 1
    · exact hlt
    · have hge : 1 ≤ t := by grind
      have hprod : (tau + dt) * 1 ≤ (tau + dt) * t :=
        Rat.mul_le_mul_of_nonneg_left hge (by grind)
      grind

/-- MeanField finite arrival is the sharp clock: rate `t = 1`
in the discrete bridge forces `tau = 0`. PreparedMeanField's
unit-rate arrival and a zero-width interface are one claim. -/
theorem meanfield_arrival_sharp {tau dt : Rat}
    (h : (tau + dt) * 1 = dt) : tau = 0 := by grind

/-- MeanField reflection is anti-order: rate `t = 2` forces
negative clock `tau = -dt / 2`, the order gate's anti-order
sign. Period-two reflection cannot come from a positive
relaxation clock. -/
theorem meanfield_reflection_antior {tau dt : Rat}
    (h : (tau + dt) * 2 = dt) : tau = -dt / 2 := by grind

/-- Closed-package merger capstone: geometry, cold front,
Stefan front, and mean-field discrete clock all agree with
one clock or the merger dies. -/
theorem closed_bridge_capstone {sigma a xi c tau x R rEff v T
    dt t : Rat}
    (hgeo : sigma = a * xi) (hclock : sigma = c * tau)
    (hx : 0 < x) (hR : (1 + x) * rEff = R) (hRpos : 0 < R)
    (hfront : sigma = v * T) (hv : v = c) (hc : c ≠ 0)
    (htau : 0 < tau) (hdt : 0 < dt)
    (hmf : (tau + dt) * t = dt) :
    a * xi = c * tau ∧ 0 < rEff ∧ T = tau ∧
      0 < t ∧ t < 1 :=
  ⟨geometry_clock_overdetermine hgeo hclock,
   coldfront_sign_preserved hx hR hRpos,
   stefan_front_clock hfront hclock hv hc,
   (meanfield_discrete_clock htau hdt hmf).1,
   (meanfield_discrete_clock htau hdt hmf).2⟩

end

end LeanPool.InterfaceResponseClock
