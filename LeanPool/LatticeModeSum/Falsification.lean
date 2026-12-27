/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeModeSum.Cutoff

/-!
# Lattice mode sums: falsification and capstone

Candidate model only. Claims only what Lean proves.
Kill criteria are exact conditionals: an observed
value in a stated exclusion region cannot equal the
corresponding model quantity, so such an observation
falsifies the declared model assumptions. No
measurement is asserted. Fence and credits as in
`Basic`: finite-chain sums and thermodynamics, not
StringModes single-spectrum discrimination; Zenodo
10.5281/zenodo.24525538 (CC BY 4.0, distinct from
this Apache-2.0 source); C19 foundation Greg D.
Partin (c19-core), credited distinctly, not a
coauthor.
-/

namespace LeanPool.LatticeModeSum

public section

/-- Main: falsification kill criteria. Dispersion per
site at or below `2 / 3`, squared-frequency per site
at or above `f0^2 / 3`, surrogate heat capacity per
site above `1`, a cutoff-doubling factor below `3`
or at least `4`, a mode count below threshold other
than the threshold index, or zero-point per site
other than `h * f0 / 4` each exclude the declared
model quantity. -/
theorem falsification_kill_criteria
    {h f0 T : Rat} {N M K : Nat}
    (hh : 0 < h) (hf0 : 0 < f0) (hT : 0 < T)
    (hN : 1 ≤ N) (hM : M ≤ N) (hK : 1 ≤ K) :
    (∀ obs : Rat, obs ≤ 2 / 3 →
        obs ≠ modeSum (fun k => dispersion k N) N / N)
      ∧ (∀ obs : Rat, f0 ^ 2 / 3 ≤ obs →
          obs ≠ modeSum (fun k =>
            modeFreqSq f0 k N) N / N)
      ∧ (∀ obs : Rat, 1 < obs →
          obs ≠ modeSum (fun k =>
            heatCapMode T (modeFreq f0 k N)) N / N)
      ∧ (∀ obs : Rat, obs < 3 ∨ 4 ≤ obs →
          obs ≠ 4 - 2 / ((K : Rat) + 1))
      ∧ countLE N M = M
      ∧ (∀ obs : Rat, obs ≠ h * f0 / 4 →
          obs ≠ modeSum (fun k =>
            zeroPointMode h (modeFreq f0 k N)) N / N) := by
  have hper := per_site_limit_enclosures hh hf0 hN
    (Nat.le_refl N)
  have hcap := heat_capacity_surrogate_bounds hT hf0 hN
  have hdbl := cutoff_doubling_obstruction
    (delta := (1 : Rat)) (by grind) hK
  refine ⟨fun obs hobs heq => by grind,
    fun obs hobs heq => by grind,
    fun obs hobs heq => by grind,
    fun obs hobs heq => by
      rcases hobs with hlt | hge <;> grind,
    countLE_of_ge hM,
    fun obs hobs heq => by grind⟩

/-- Main: capstone. Exact power sums, enclosed
spectrum with exact spacing, exact density-of-states
counting, exact frequency, squared-frequency,
dispersion, zero-point, equipartition and thermal
totals, classical and surrogate heat-capacity bounds,
per-site enclosures with explicit shrinking errors,
and the quantified cutoff obstruction with doubling
factor in `[3, 4)`: the normalized chain is enclosed
at every `N` while the unnormalized cutoff sum
diverges quadratically. Candidate declared model
only; no branch derivation, no Bose factor, and no
C19 dynamics are claimed. -/
theorem capstone_lattice_mode_sum
    {h f0 T delta B : Rat} {N M K J : Nat}
    (hh : 0 < h) (hf0 : 0 < f0) (hT : 0 < T)
    (hdelta : 0 < delta) (hN : 2 ≤ N) (hM : M ≤ N)
    (hK : 1 ≤ K) (hKB : 2 * B / delta < K)
    (hKJ : K ≤ J) :
    sumPow 1 N = N * (N + 1) / 2
      ∧ sumPow 2 N = N * (N + 1) * (2 * N + 1) / 6
      ∧ 0 < modeFreq f0 1 N ∧ modeFreq f0 N N < f0
      ∧ modeFreq f0 2 N - modeFreq f0 1 N
        = f0 / ((N : Rat) + 1)
      ∧ countLE N M = M
      ∧ modeSum (fun k => modeFreq f0 k N) N
        = f0 * N / 2
      ∧ modeSum (fun k => dispersion k N) N / N
        = 2 / 3 + 1 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ modeSum (fun _ => equipartitionMode T) N
        = N * T
      ∧ modeSum (fun k =>
          thermalMode T (modeFreq f0 k N)) N ≤ N * T
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N ≤ N
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        < f0 ^ 2 / 3
      ∧ B < modeSum (fun k => cutoffFreq delta k) J
      ∧ 3 ≤ 4 - 2 / ((K : Rat) + 1)
      ∧ 4 - 2 / ((K : Rat) + 1) < 4 := by
  have hN1 : 1 ≤ N := by grind
  have hspec := spectrum_bounds hf0 (k := 1) (N := N)
    (by grind) hN1
  have hspecN := spectrum_bounds hf0 (k := N) (N := N)
    hN1 (Nat.le_refl N)
  have hper := per_site_limit_enclosures hh hf0 hN1
    (Nat.le_refl N)
  have hcut := cutoff_sum_exact_diverges hdelta hKB hKJ
  have hdbl := cutoff_doubling_obstruction hdelta hK
  refine ⟨sumPow_one N, sumPow_two N, hspec.1,
    hspecN.2.1, modeFreq_spacing f0 1 N,
    countLE_of_ge hM, modeFreq_sum f0 N, hper.2.2.2.1,
    hper.2.1, (equipartition_total (by grind)).2.2.1,
    (thermal_surrogate_bounds hT hf0).2.1,
    (heat_capacity_surrogate_bounds hT hf0 hN1).2.1,
    hper.2.2.2.2.1, hcut.2.2.1, hdbl.2.1, hdbl.2.2.1⟩

end

end LeanPool.LatticeModeSum
