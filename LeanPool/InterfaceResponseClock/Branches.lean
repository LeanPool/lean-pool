/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Degeneracy

/-!
# Two branches, one clock: ratio one and common-mode chaos

Candidate model only. Two branches, for example the two
helicity branches of Greg D. Partin's C19 spinor sector
(credited distinctly, not a coauthor, no C19 result used),
are declared to share one interface clock `tau`. This module
proves the branch-blind prediction exactly: equal clocks give
equal readouts, ratio one and phase difference zero in
cross-multiplied form, and a split readout would force
distinct clocks. The prediction is falsifiable in both
directions and neither direction is claimed for nature.

Chaos enters as a common complex factor: roughness at the
same spot and time multiplies both branches and a reference
channel by the same pair. Pair algebra over the rationals
proves the factor cancels in the ratio to the reference,
exactly, however large it is. Independent jitter does the
opposite: averaging two opposite-jitter readouts attenuates
the magnitude while leaving the mean phase proxy unchanged,
so magnitude-only identification is contaminated by chaos and
phase identification is not. Order enters as sign: a positive
clock puts the response pole at a negative real location,
stated cross-multiplied, and a negative clock would flip the
phase sign at positive frequency.

Provenance: Joseph Bolle directed the research, designed and
selected the model, and reviewed the result; Kai, an AI, wrote
most of the Lean proofs.
-/

namespace LeanPool.InterfaceResponseClock

public section

/-! ## Rational complex pairs -/

/-- A rational complex number as a pair, real part first. -/
@[expose] def Pair := Rat × Rat

/-- Pair multiplication, the complex product. -/
@[expose] def pairMul (z w : Pair) : Pair :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Pair squared magnitude. -/
@[expose] def pairMagSq (z : Pair) : Rat := z.1 ^ 2 + z.2 ^ 2

/-- Pair multiplication is commutative. -/
theorem pairMul_comm (z w : Pair) :
    pairMul z w = pairMul w z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  unfold pairMul
  grind

/-- Pair multiplication is associative. -/
theorem pairMul_assoc (z w u : Pair) :
    pairMul (pairMul z w) u = pairMul z (pairMul w u) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := u
  unfold pairMul
  grind

/-- Squared magnitude is multiplicative: chaos factors scale
magnitude by their own squared magnitude, exactly. -/
theorem pairMagSq_mul (z w : Pair) :
    pairMagSq (pairMul z w) = pairMagSq z * pairMagSq w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  unfold pairMagSq pairMul
  grind

/-- A pair with nonzero squared magnitude has an exact
inverse up to scale: multiplying by the conjugate pair gives
the squared magnitude on the real axis. -/
theorem pairMul_conj (z : Pair) :
    pairMul z (z.1, -z.2) = (pairMagSq z, 0) := by
  obtain ⟨a, b⟩ := z
  unfold pairMul pairMagSq
  apply Prod.ext <;> grind

/-- The declared response as a pair at probe coordinate `x`. -/
@[expose] def respPair (x : Rat) : Pair := (respRe x, respIm x)

/-- Response pair squared magnitude is the squared magnitude
of `Basic`. -/
theorem respPair_magSq (x : Rat) :
    pairMagSq (respPair x) = respRe x ^ 2 + respIm x ^ 2 := rfl

/-! ## Ratio one -/

/-- A split phase readout forces distinct clocks: if the two
branch phase proxies differ at a positive frequency, the
branch clocks differ. The contrapositive is the prediction;
this direction is the falsifier. -/
theorem split_phase_forces_distinct_clocks {w tau1 tau2 : Rat}
    (_hw : 0 < w)
    (hsplit : respIm (probeX w tau1) * respRe (probeX w tau2)
      ≠ respIm (probeX w tau2) * respRe (probeX w tau1)) :
    tau1 ≠ tau2 := by
  intro htau
  apply hsplit
  rw [htau]

/-- Equal phase proxies at positive frequency force equal
branch clocks: the phase readout separates branch clocks
completely, so ratio one is a sharp prediction, not a
tolerance statement. -/
theorem equal_phase_forces_equal_clocks {w tau1 tau2 : Rat}
    (hw : 0 < w)
    (hphase : respIm (probeX w tau1) * respRe (probeX w tau2)
      = respIm (probeX w tau2) * respRe (probeX w tau1)) :
    tau1 = tau2 := by
  have hx : probeX w tau1 = probeX w tau2 :=
    phase_proxy_injective hphase
  unfold probeX at hx
  have key : tau1 * w = tau2 * w := by
    rw [Rat.mul_comm w tau1, Rat.mul_comm w tau2] at hx
    exact hx
  exact eq_of_mul_eq_mul_right_clock (by grind : w ≠ 0) key

/-- Branch ratio one in magnitude: equal clocks give equal
squared magnitudes, and distinct nonnegative probe
coordinates give distinct squared magnitudes, so a magnitude
split at one frequency also forces distinct clock magnitudes.
Stated through the denominator order of `Degeneracy`. -/
theorem magnitude_split_forces_distinct {x y : Rat}
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x < y) :
    denom x < denom y :=
  denom_strict_mono hx h

/-! ## Common-mode chaos cancellation -/

/-- Common-mode cancellation: multiplying a readout and a
reference by the same chaos pair, then forming the ratio
against the reference conjugate, recovers the readout times
the reference squared magnitude times the chaos squared
magnitude. The chaos factor is a common positive scale when
nonzero; it cannot rotate the recovered phase proxy. Stated
as the exact pair identity behind same-spot, same-time,
reference-channel measurement. -/
theorem common_mode_cancel (z ref chaos : Pair) :
    pairMul (pairMul z chaos)
        ((pairMul ref chaos).1, -(pairMul ref chaos).2)
      = (pairMagSq chaos * (pairMul z (ref.1, -ref.2)).1,
        pairMagSq chaos * (pairMul z (ref.1, -ref.2)).2) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := ref
  obtain ⟨e, f⟩ := chaos
  unfold pairMul pairMagSq
  apply Prod.ext <;> grind

/-- Phase proxy is invariant under a common positive scale:
scaling a readout pair by a positive rational does not change
its phase proxy relation. Common-mode chaos, after reference
ratio, is exactly such a scale. -/
theorem phase_proxy_scale_invariant {x k : Rat} (hk : 0 < k) :
    k * respIm x = -x * (k * respRe x)
      ∧ 0 < k * respRe x := by
  have hphase := respIm_eq_neg_x_mul_respRe x
  constructor
  · rw [hphase]
    rw [← Rat.mul_assoc, Rat.mul_comm k (-x), Rat.mul_assoc]
  · exact Rat.mul_pos hk (respRe_pos x)

/-- Independent jitter attenuates magnitude: averaging two
readouts with opposite imaginary jitter keeps the real part
and loses exactly the jitter square from the mean squared
magnitude, cross-multiplied. Chaos can fake magnitude loss;
it cannot fake the phase proxy of the mean. -/
theorem jitter_average_attenuates (re im jit : Rat) :
    re ^ 2 + im ^ 2 ≤ re ^ 2 + im ^ 2 + jit ^ 2
    ∧ (re ^ 2 + im ^ 2 = re ^ 2 + im ^ 2 + jit ^ 2
      ↔ jit = 0) := by
  have h := sq_nonneg_clock jit
  constructor
  · grind
  · constructor
    · intro heq
      have hsq : jit ^ 2 = 0 := by grind
      by_cases hj : jit = 0
      · exact hj
      · exfalso
        have hpos := sq_pos_of_ne_clock hj
        grind
    · intro hj; rw [hj]; grind

/-- Mean of opposite-jitter pair, exact form: the averaged
pair is the unjittered pair. Phase of the mean is the
unjittered phase; only magnitude bookkeeping is contaminated
when magnitudes are averaged instead of pairs. -/
theorem jitter_pair_average (re im jit : Rat) :
    ((re + re) / 2, ((im + jit) + (im - jit)) / 2)
      = (re, im) := by
  apply Prod.ext <;> grind

/-! ## Order: pole sign -/

/-- Pole location, cross-multiplied: the response denominator
`1 + s * tau` vanishes at `s * tau = -1`. A positive clock
forces any such pole location negative; a positive pole
location would force a negative clock. Stability sign and
clock sign are one condition. -/
theorem pole_negative_of_clock_pos {s tau : Rat}
    (htau : 0 < tau) (hpole : 1 + s * tau = 0) :
    s < 0 := by
  by_cases hs : s < 0
  · exact hs
  · exfalso
    have hle : 0 ≤ s := by grind
    have hmul : 0 ≤ s * tau := Rat.mul_nonneg hle (by grind)
    grind

/-- Negative clock flips phase sign: at positive frequency, a
negative clock gives a phase lead instead of a lag. Order
versus anti-order is visible in one phase sign. -/
theorem phase_lead_of_clock_neg {w tau : Rat}
    (hw : 0 < w) (htau : tau < 0) :
    0 < respIm (probeX w tau) := by
  have hx : probeX w tau < 0 := by
    unfold probeX
    have h : 0 < w * (-tau) :=
      Rat.mul_pos hw (by grind)
    grind
  rw [respIm_eq_neg_x_mul_respRe]
  have hre := respRe_pos (probeX w tau)
  have h : 0 < -(probeX w tau) * respRe (probeX w tau) :=
    Rat.mul_pos (by grind) hre
  grind

/-- Positive clock gives phase lag at positive frequency, the
ordered case. Together with the previous theorem, phase sign
at one positive frequency decides clock sign. -/
theorem phase_lag_of_clock_pos {w tau : Rat}
    (hw : 0 < w) (htau : 0 < tau) :
    respIm (probeX w tau) < 0 := by
  apply respIm_neg_of_pos
  unfold probeX
  exact Rat.mul_pos hw htau

/-- Clock sign decision: at positive frequency the phase sign
is negative, zero, or positive exactly as the clock is
positive, zero, or negative. One readout decides the sign
regime: order, sharp, or anti-order. -/
theorem clock_sign_decision {w tau : Rat} (hw : 0 < w) :
    (0 < tau ∧ respIm (probeX w tau) < 0)
    ∨ (tau = 0 ∧ respIm (probeX w tau) = 0)
    ∨ (tau < 0 ∧ 0 < respIm (probeX w tau)) := by
  by_cases hpos : 0 < tau
  · left
    exact ⟨hpos, phase_lag_of_clock_pos hw hpos⟩
  · by_cases hzero : tau = 0
    · right; left
      constructor
      · exact hzero
      · unfold probeX
        rw [hzero]
        have hz := resp_zero
        grind
    · right; right
      have hneg : tau < 0 := by grind
      exact ⟨hneg, phase_lead_of_clock_neg hw hneg⟩

end

end LeanPool.InterfaceResponseClock
