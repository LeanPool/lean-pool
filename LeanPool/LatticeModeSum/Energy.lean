/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeModeSum.Spectrum

/-!
# Lattice mode sums: energy totals

Candidate model only. Claims only what Lean proves.

Exact finite-sum identities for the declared chain:
the acoustic frequency sum is exactly `f0 * N / 2`,
the squared-frequency sum and dispersion sum have
exact rational closed forms from the second power
sum, the zero-point total is exactly `h * f0 * N / 4`,
classical equipartition gives exactly `N * T` with
kinetic and potential halves `N * T / 2` each, and
the declared rational freeze-out surrogate has
per-mode and total enclosures between frozen and
classical values. Every identity is a finite sum
proved through the induction closed forms in
`Basic`; no limit is taken and no infinite series
appears.

Background and credits
as in `Basic`: Zenodo 10.5281/zenodo.24525538
(CC BY 4.0, distinct from this Apache-2.0 source),
C19 foundation Greg D. Partin (c19-core), credited
distinctly, not a coauthor.
-/

namespace LeanPool.LatticeModeSum

public section

/-! ## Exact frequency sums -/

/-- The acoustic frequency sum over all `N` modes is
exactly `f0 * N / 2`: the `(N + 1)` denominator of
the branch cancels the `(N + 1)` in the first power
sum. This cancellation is the finite-chain identity
behind the exact per-site value. -/
theorem modeFreq_sum (f0 : Rat) (N : Nat) :
    modeSum (fun k => modeFreq f0 k N) N
      = f0 * N / 2 := by
  have hcong : modeSum (fun k => modeFreq f0 k N) N
      = modeSum (fun k =>
          (f0 / ((N : Rat) + 1)) * k) N := by
    apply modeSum_congr
    intro k _ _
    unfold modeFreq
    have hne : ((N : Rat) + 1) ≠ 0 := by
      have h := castSuccPos N; grind
    grind
  rw [hcong, modeSum_mul_const]
  have hpow : modeSum (fun k => (k : Rat)) N
      = sumPow 1 N := by
    rw [sumPow_eq_modeSum]
    apply modeSum_congr
    intro k _ _
    grind
  rw [hpow, sumPow_one]
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- Main: exact acoustic frequency sum, with the
mean mode frequency exactly half the scale and the
sum strictly between the fundamental-only and
top-only trivial bounds for a nonempty chain. -/
theorem mode_freq_sum_exact {f0 : Rat} {N : Nat}
    (hf0 : 0 < f0) (hN : 1 ≤ N) :
    modeSum (fun k => modeFreq f0 k N) N = f0 * N / 2
      ∧ modeSum (fun k => modeFreq f0 k N) N / N
        = f0 / 2
      ∧ 0 < modeSum (fun k => modeFreq f0 k N) N
      ∧ modeSum (fun k => modeFreq f0 k N) N < f0 * N := by
  rw [modeFreq_sum]
  have hNpos : (0 : Rat) < N := castPos hN
  have hprod : 0 < f0 * N := Rat.mul_pos hf0 hNpos
  refine ⟨rfl, by grind, by grind, by grind⟩

/-- The squared-frequency sum has the exact closed
form from the second power sum. -/
theorem modeFreqSq_sum (f0 : Rat) (N : Nat) :
    modeSum (fun k => modeFreqSq f0 k N) N
      = f0 ^ 2 * (N * (N + 1) * (2 * N + 1) / 6)
        / ((N : Rat) + 1) ^ 2 := by
  have hcong : modeSum (fun k => modeFreqSq f0 k N) N
      = modeSum (fun k =>
          (f0 ^ 2 / ((N : Rat) + 1) ^ 2) * (k : Rat) ^ 2)
          N := by
    apply modeSum_congr
    intro k _ _
    unfold modeFreqSq modeFreq
    have hne : ((N : Rat) + 1) ≠ 0 := by
      have h := castSuccPos N; grind
    grind
  rw [hcong, modeSum_mul_const, ← sumPow_eq_modeSum,
    sumPow_two]
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- The dispersion sum has the exact closed form
`N - N * (2 * N + 1) / (6 * (N + 1))`: twice the
wave-number sum minus the squared wave-number sum. -/
theorem dispersion_sum (N : Nat) :
    modeSum (fun k => dispersion k N) N
      = N - N * (2 * N + 1) / (6 * ((N : Rat) + 1)) := by
  have hcong : modeSum (fun k => dispersion k N) N
      = modeSum (fun k =>
          2 * waveNumber k N - (waveNumber k N) ^ 2) N := by
    apply modeSum_congr
    intro k _ _
    unfold dispersion
    grind
  rw [hcong, modeSum_sub]
  have hlin : modeSum (fun k => 2 * waveNumber k N) N
      = N := by
    have h1 : modeSum (fun k => 2 * waveNumber k N) N
        = modeSum (fun k => modeFreq 2 k N) N := by
      apply modeSum_congr
      intro k _ _
      unfold modeFreq waveNumber
      grind
    rw [h1, modeFreq_sum]
    grind
  have hsq : modeSum (fun k => (waveNumber k N) ^ 2) N
      = N * (2 * N + 1) / (6 * ((N : Rat) + 1)) := by
    have h1 := modeFreqSq_sum 1 N
    have h2 : modeSum (fun k => (waveNumber k N) ^ 2) N
        = modeSum (fun k => modeFreqSq 1 k N) N := by
      apply modeSum_congr
      intro k _ _
      unfold modeFreqSq modeFreq waveNumber
      grind
    rw [h2, h1]
    have hne : ((N : Rat) + 1) ≠ 0 := by
      have h := castSuccPos N; grind
    grind
  rw [hlin, hsq]

/-- Main: squared-frequency and dispersion sums in
exact closed form, with the dispersion total
strictly between half and all of the mode count for
a nonempty chain, as the per-mode bounds require. -/
theorem squared_and_dispersion_sums
    {f0 : Rat} {N : Nat} (hf0 : 0 < f0) (hN : 1 ≤ N) :
    modeSum (fun k => modeFreqSq f0 k N) N
        = f0 ^ 2 * N * (2 * N + 1)
          / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => dispersion k N) N
        = N - N * (2 * N + 1) / (6 * ((N : Rat) + 1))
      ∧ (N : Rat) / 2
        < modeSum (fun k => dispersion k N) N
      ∧ modeSum (fun k => dispersion k N) N < N
      ∧ 0 < modeSum (fun k => modeFreqSq f0 k N) N := by
  have hsq := modeFreqSq_sum f0 N
  have hdisp := dispersion_sum N
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  have hNpos : (0 : Rat) < N := castPos hN
  have hfrac : 0 < N * (2 * N + 1)
      / (6 * ((N : Rat) + 1)) := by
    rw [Rat.lt_div_iff (by
      have h1 := castSuccPos N
      have h2 : (0 : Rat) < 6 * ((N : Rat) + 1) := by
        grind
      exact h2)]
    have h3 : (0 : Rat) < (N : Rat) * (2 * N + 1) :=
      Rat.mul_pos hNpos (by
        have h4 := castNonneg N; grind)
    grind
  have hfrac2 : N * (2 * N + 1) / (6 * ((N : Rat) + 1))
      < N / 2 := by
    rw [Rat.div_lt_iff (by
      have h1 := castSuccPos N; grind)]
    have h5 : (0 : Rat) ≤ (N : Rat) * N :=
      Rat.mul_nonneg (castNonneg N) (castNonneg N)
    grind
  refine ⟨by rw [hsq]; grind, hdisp, by grind,
    by grind, ?_⟩
  rw [hsq]
  have h6 : 0 < f0 ^ 2 := by
    have h := Rat.mul_pos hf0 hf0; grind
  have h7 : 0 < (N : Rat) * (N + 1)
      * (2 * N + 1) / 6 := by
    rw [Rat.lt_div_iff (by grind)]
    have h8 : (0 : Rat) < (N : Rat) * ((N : Rat) + 1) :=
      Rat.mul_pos hNpos (castSuccPos N)
    have h9 : (0 : Rat)
        < (N : Rat) * ((N : Rat) + 1) * (2 * N + 1) :=
      Rat.mul_pos h8 (by
        have h4 := castNonneg N; grind)
    grind
  rw [Rat.lt_div_iff (by
    have h10 : (0 : Rat) < ((N : Rat) + 1) ^ 2 := by
      have h := Rat.mul_pos (castSuccPos N)
        (castSuccPos N)
      grind
    exact h10)]
  have h11 := Rat.mul_pos h6 h7
  grind

/-! ## Zero-point and equipartition totals -/

/-- Main: the zero-point total of the chain is
exactly `h * f0 * N / 4`, per site exactly
`h * f0 / 4`, with no finite-size correction at any
`N`: the cancellation in the frequency sum makes
the intensive zero-point energy exact, not
asymptotic. -/
theorem zero_point_total_exact
    {h f0 : Rat} {N : Nat}
    (hh : 0 < h) (hf0 : 0 < f0) (hN : 1 ≤ N) :
    modeSum (fun k =>
        zeroPointMode h (modeFreq f0 k N)) N
        = h * f0 * N / 4
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ 0 < modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N := by
  have hcong : modeSum (fun k =>
        zeroPointMode h (modeFreq f0 k N)) N
      = (h / 2)
        * modeSum (fun k => modeFreq f0 k N) N := by
    rw [← modeSum_mul_const]
    apply modeSum_congr
    intro k _ _
    unfold zeroPointMode
    grind
  rw [hcong, modeFreq_sum]
  have hNpos : (0 : Rat) < N := castPos hN
  have hprod : 0 < h * f0 * N :=
    Rat.mul_pos (Rat.mul_pos hh hf0) hNpos
  refine ⟨by grind, by grind, by grind⟩

/-- Main: classical equipartition. Each mode carries
kinetic `T / 2` and potential `T / 2`; the kinetic
total and potential total are each exactly
`N * T / 2` and the thermal total is exactly
`N * T`, in declared units with Boltzmann constant
`1`. Frequency independence is the content: the
total does not see the spectrum at all. -/
theorem equipartition_total {T : Rat} {N : Nat}
    (hT : 0 ≤ T) :
    equipartitionMode T = T
      ∧ modeSum (fun _ => T / 2) N = N * T / 2
      ∧ modeSum (fun _ => equipartitionMode T) N
        = N * T
      ∧ 0 ≤ modeSum (fun _ => equipartitionMode T) N
      ∧ modeSum (fun _ => equipartitionMode T) N
        = modeSum (fun _ => T / 2) N
          + modeSum (fun _ => T / 2) N := by
  unfold equipartitionMode
  rw [modeSum_const, modeSum_const]
  have hN := castNonneg N
  have hprod : (0 : Rat) ≤ (N : Rat) * T :=
    Rat.mul_nonneg hN hT
  refine ⟨by grind, by grind, by grind, by grind,
    by grind⟩

/-! ## Thermal surrogate enclosures -/

/-- Per-mode thermal surrogate enclosure: between
zero and the classical value `T`, at least `T / 2`
for modes at or below temperature (`f ≤ T`), at most
`T / 2` for frozen modes (`T ≤ f`), and exactly `T`
at zero frequency. -/
theorem thermalMode_bounds {T f : Rat}
    (hT : 0 < T) (hf : 0 ≤ f) :
    0 ≤ thermalMode T f
      ∧ thermalMode T f ≤ T
      ∧ (f ≤ T → T / 2 ≤ thermalMode T f)
      ∧ (T ≤ f → thermalMode T f ≤ T / 2)
      ∧ thermalMode T 0 = T := by
  unfold thermalMode
  have hden : (0 : Rat) < T + f := by grind
  have hsq : (0 : Rat) < T ^ 2 := by
    have h := Rat.mul_pos hT hT; grind
  refine ⟨le_div_of_mul_le hden (by grind),
    div_le_of_le_mul hden (by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show T ≤ T + f by grind) (by grind : (0:Rat) ≤ T)
      grind),
    fun hfT => le_div_of_mul_le hden (by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show T + f ≤ 2 * T by grind)
        (by grind : (0:Rat) ≤ T / 2)
      grind),
    fun hTf => div_le_of_le_mul hden (by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show 2 * T ≤ T + f by grind)
        (by grind : (0:Rat) ≤ T / 2)
      grind),
    by grind⟩

/-- The thermal surrogate decreases as mode frequency
increases at fixed temperature: higher modes freeze
out first. -/
theorem thermalMode_antitone {T f g : Rat}
    (hT : 0 < T) (hf : 0 ≤ f) (hfg : f ≤ g) :
    thermalMode T g ≤ thermalMode T f := by
  unfold thermalMode
  have hdenf : (0 : Rat) < T + f := by grind
  have hdeng : (0 : Rat) < T + g := by grind
  apply div_le_of_le_mul hdeng
  have hne : (T + f) ≠ 0 := by grind
  have hdiv : T ^ 2 / (T + f) * (T + f) = T ^ 2 := by
    grind
  have hpos : (0 : Rat) ≤ T ^ 2 / (T + f) :=
    le_div_of_mul_le hdenf (by
      have h := sq_nonneg' T; grind)
  have hle := Rat.mul_le_mul_of_nonneg_left
    (show T + f ≤ T + g by grind) hpos
  grind

/-- Main: thermal surrogate total enclosures. The
total lies between zero and the classical total
`N * T`, and above the uniform lower bound obtained
from the top frequency: every mode contributes at
least `T^2 / (T + f0)`, so the total is at least
`N * T^2 / (T + f0)`. At temperature at or above the
scale, every mode is at least half classical and the
total is at least `N * T / 2`. -/
theorem thermal_surrogate_bounds
    {T f0 : Rat} {N : Nat}
    (hT : 0 < T) (hf0 : 0 < f0) :
    0 ≤ modeSum (fun k =>
        thermalMode T (modeFreq f0 k N)) N
      ∧ modeSum (fun k =>
          thermalMode T (modeFreq f0 k N)) N ≤ N * T
      ∧ (N : Rat) * (T ^ 2 / (T + f0))
        ≤ modeSum (fun k =>
            thermalMode T (modeFreq f0 k N)) N
      ∧ (f0 ≤ T → (N : Rat) * T / 2
          ≤ modeSum (fun k =>
              thermalMode T (modeFreq f0 k N)) N) := by
  have hmode : ∀ k : Nat, 1 ≤ k → k ≤ N →
      0 ≤ thermalMode T (modeFreq f0 k N)
        ∧ thermalMode T (modeFreq f0 k N) ≤ T
        ∧ T ^ 2 / (T + f0)
          ≤ thermalMode T (modeFreq f0 k N) := by
    intro k hk hkN
    obtain ⟨hfpos, hflt⟩ := modeFreq_bounds hf0 hk hkN
    obtain ⟨h0, hTle, -, -, -⟩ :=
      thermalMode_bounds (f := modeFreq f0 k N) hT (by grind)
    refine ⟨h0, hTle, ?_⟩
    have hanti := thermalMode_antitone hT
      (show (0 : Rat) ≤ modeFreq f0 k N by grind)
      (show modeFreq f0 k N ≤ f0 by grind)
    unfold thermalMode at hanti
    exact hanti
  refine ⟨modeSum_nonneg N
      (fun k hk hkN => (hmode k hk hkN).1),
    modeSum_le_const N
      (fun k hk hkN => (hmode k hk hkN).2.1),
    const_le_modeSum N
      (fun k hk hkN => (hmode k hk hkN).2.2),
    fun hf0T => ?_⟩
  have hhalf : (N : Rat) * (T / 2)
      ≤ modeSum (fun k =>
          thermalMode T (modeFreq f0 k N)) N := by
    apply const_le_modeSum
    intro k hk hkN
    obtain ⟨hfpos, hflt⟩ := modeFreq_bounds hf0 hk hkN
    obtain ⟨-, -, hge, -, -⟩ :=
      thermalMode_bounds (f := modeFreq f0 k N) hT (by grind)
    exact hge (by grind)
  grind

end

end LeanPool.LatticeModeSum
