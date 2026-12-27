/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeModeSum.Energy

/-!
# Lattice mode sums: heat capacity and per-site limits

Candidate model only. Claims only what Lean proves.

Heat-capacity style statements in the declared
classical model: the classical total energy
`classicalEnergy e0 N T = e0 + N * T` has exact
difference quotient `N` at every temperature step, so
the classical heat capacity per site is exactly `1`
in declared units. The declared freeze-out surrogate
`heatCapMode T f = T * (T + 2 * f) / (T + f)^2`
satisfies the exact deficit identity
`1 - heatCapMode T f = f^2 / (T + f)^2`, lies in
`[0, 1]`, is at least `3 / 4` for modes at or below
temperature and at most `3 / 4` for frozen modes, and
its total is enclosed between `0` and `N`, with the
Dulong-Petit style lower bound `3 * N / 4` once
temperature reaches the frequency scale.

Large-`N` per-site enclosures with explicit error
terms: mean frequency and zero-point energy per site
are exact at every `N`; squared-frequency per site
is `f0^2 * (1 / 3 - 1 / (6 * (N + 1)))` and
dispersion per site is `2 / 3 + 1 / (6 * (N + 1))`,
so both approach their limits from a declared side
with error exactly `1 / (6 * (N + 1))` (times
`f0^2`), shrinking as `N` grows. Fence and credits as in `Basic`: finite-chain
thermodynamics, not StringModes single-spectrum
discrimination; Zenodo 10.5281/zenodo.24525538
(CC BY 4.0, distinct from this Apache-2.0 source);
C19 foundation Greg D. Partin (c19-core), credited
distinctly, not a coauthor.
-/

namespace LeanPool.LatticeModeSum

public section

/-! ## Classical heat capacity -/

/-- Main: classical heat capacity as an exact
difference quotient. For any nonzero temperature
step, `(E(T + d) - E(T)) / d = N` exactly, the
per-site value is exactly `1`, and the energy is
strictly increasing in temperature for a nonempty
chain. No derivative limit is needed because the
declared classical energy is exactly linear. -/
theorem heat_capacity_classical
    {e0 T d : Rat} {N : Nat}
    (hN : 1 ≤ N) (hd : d ≠ 0) :
    (classicalEnergy e0 N (T + d)
        - classicalEnergy e0 N T) / d = N
      ∧ ((classicalEnergy e0 N (T + d)
          - classicalEnergy e0 N T) / d) / N = 1
      ∧ classicalEnergy e0 N (T + d)
        - classicalEnergy e0 N T = N * d
      ∧ (0 < d → classicalEnergy e0 N T
          < classicalEnergy e0 N (T + d)) := by
  unfold classicalEnergy
  have hNpos : (0 : Rat) < N := castPos hN
  have hNne : (N : Rat) ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, fun hdpos => ?_⟩
  have h := Rat.mul_pos hNpos hdpos
  grind

/-! ## Surrogate heat capacity -/

/-- Exact deficit identity for the heat-capacity
surrogate: `1 - heatCapMode T f = f^2 / (T + f)^2`.
The deficit from the classical value is a square
ratio, hence nonnegative and vanishing exactly at
zero frequency. -/
theorem heatCapMode_deficit {T f : Rat}
    (hT : 0 < T) (hf : 0 ≤ f) :
    1 - heatCapMode T f = f ^ 2 / (T + f) ^ 2 := by
  unfold heatCapMode
  have hpos : (0 : Rat) < T + f := by grind
  have hne : (T + f) ^ 2 ≠ 0 := by
    have h := Rat.mul_pos hpos hpos
    have heq : (T + f) ^ 2 = (T + f) * (T + f) := by
      grind
    grind
  grind

/-- Per-mode surrogate heat-capacity bounds: in
`[0, 1]`, at least `3 / 4` when `f ≤ T`, at most
`3 / 4` when `T ≤ f`, exactly `1` at `f = 0`, and
exactly `3 / 4` at `f = T`. -/
theorem heatCapMode_bounds {T f : Rat}
    (hT : 0 < T) (hf : 0 ≤ f) :
    0 ≤ heatCapMode T f
      ∧ heatCapMode T f ≤ 1
      ∧ (f ≤ T → 3 / 4 ≤ heatCapMode T f)
      ∧ (T ≤ f → heatCapMode T f ≤ 3 / 4)
      ∧ heatCapMode T 0 = 1
      ∧ heatCapMode T T = 3 / 4 := by
  have hdef := heatCapMode_deficit hT hf
  have hden : (0 : Rat) < (T + f) ^ 2 := by
    have h := Rat.mul_pos (show (0:Rat) < T + f by grind)
      (show (0:Rat) < T + f by grind)
    grind
  have hdefnn : 0 ≤ f ^ 2 / (T + f) ^ 2 :=
    le_div_of_mul_le hden (by
      have h := sq_nonneg' f; grind)
  have hnonneg : 0 ≤ heatCapMode T f := by
    unfold heatCapMode
    apply le_div_of_mul_le hden
    have h1 : (0 : Rat) ≤ T * (T + 2 * f) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hge : f ≤ T → 3 / 4 ≤ heatCapMode T f := by
    intro hfT
    have hdefle : f ^ 2 / (T + f) ^ 2 ≤ 1 / 4 := by
      apply div_le_of_le_mul hden
      have h1 : (0 : Rat) ≤ (T - f) * (T + 3 * f) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    grind
  have hle : T ≤ f → heatCapMode T f ≤ 3 / 4 := by
    intro hTf
    have hdefge : 1 / 4 ≤ f ^ 2 / (T + f) ^ 2 := by
      apply le_div_of_mul_le hden
      have h1 : (0 : Rat) ≤ (f - T) * (3 * f + T) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    grind
  refine ⟨hnonneg, by grind, hge, hle, ?_, ?_⟩
  · unfold heatCapMode
    have hne : (T + 0) ^ 2 ≠ 0 := by
      have h := Rat.mul_pos
        (show (0:Rat) < T + 0 by grind)
        (show (0:Rat) < T + 0 by grind)
      have heq : (T + 0) ^ 2 = (T + 0) * (T + 0) := by
        grind
      grind
    grind
  · unfold heatCapMode
    have hne : (T + T) ^ 2 ≠ 0 := by
      have h := Rat.mul_pos (show (0:Rat) < T + T by grind)
        (show (0:Rat) < T + T by grind)
      have heq : (T + T) ^ 2 = (T + T) * (T + T) := by
        grind
      grind
    grind

/-- Main: surrogate heat-capacity total enclosures.
The total over the chain lies between `0` and the
classical total `N`; once temperature reaches the
frequency scale every mode contributes at least
`3 / 4` and the total is at least `3 * N / 4`, the
declared-model Dulong-Petit approach; per site the
total never exceeds the classical value `1`. -/
theorem heat_capacity_surrogate_bounds
    {T f0 : Rat} {N : Nat}
    (hT : 0 < T) (hf0 : 0 < f0) (hN : 1 ≤ N) :
    0 ≤ modeSum (fun k =>
        heatCapMode T (modeFreq f0 k N)) N
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N ≤ N
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N / N ≤ 1
      ∧ (f0 ≤ T → 3 * (N : Rat) / 4
          ≤ modeSum (fun k =>
              heatCapMode T (modeFreq f0 k N)) N) := by
  have hmode : ∀ k : Nat, 1 ≤ k → k ≤ N →
      0 ≤ heatCapMode T (modeFreq f0 k N)
        ∧ heatCapMode T (modeFreq f0 k N) ≤ 1 := by
    intro k hk hkN
    obtain ⟨hfpos, -⟩ := modeFreq_bounds hf0 hk hkN
    obtain ⟨h0, h1, -, -, -, -⟩ :=
      heatCapMode_bounds (f := modeFreq f0 k N) hT
        (by grind)
    exact ⟨h0, h1⟩
  have hsum0 := modeSum_nonneg N
    (fun k hk hkN => (hmode k hk hkN).1)
  have hsum1 := modeSum_le_const N
    (fun k hk hkN => (hmode k hk hkN).2)
  have hNpos : (0 : Rat) < N := castPos hN
  refine ⟨hsum0, by grind, ?_, fun hf0T => ?_⟩
  · apply div_le_of_le_mul hNpos
    grind
  · have h34 : (N : Rat) * (3 / 4)
        ≤ modeSum (fun k =>
            heatCapMode T (modeFreq f0 k N)) N := by
      apply const_le_modeSum
      intro k hk hkN
      obtain ⟨hfpos, hflt⟩ := modeFreq_bounds hf0 hk hkN
      obtain ⟨-, -, hge, -, -, -⟩ :=
        heatCapMode_bounds (f := modeFreq f0 k N) hT
          (by grind)
      exact hge (by grind)
    grind

/-! ## Per-site enclosures -/

/-- Squared-frequency sum per site in limit-plus-error
form: `f0^2 * (1 / 3 - 1 / (6 * (N + 1)))`. -/
theorem modeFreqSq_per_site (f0 : Rat) {N : Nat}
    (hN : 1 ≤ N) :
    modeSum (fun k => modeFreqSq f0 k N) N / N
      = f0 ^ 2 * (1 / 3 - 1 / (6 * ((N : Rat) + 1))) := by
  have h1 := modeFreqSq_sum f0 N
  rw [h1]
  have hNne : (N : Rat) ≠ 0 := by
    have h := castPos hN; grind
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- Dispersion sum per site in limit-plus-error form:
`2 / 3 + 1 / (6 * (N + 1))`. -/
theorem dispersion_per_site {N : Nat} (hN : 1 ≤ N) :
    modeSum (fun k => dispersion k N) N / N
      = 2 / 3 + 1 / (6 * ((N : Rat) + 1)) := by
  rw [dispersion_sum]
  have hNne : (N : Rat) ≠ 0 := by
    have h := castPos hN; grind
  have hne : ((N : Rat) + 1) ≠ 0 := by
    have h := castSuccPos N; grind
  grind

/-- The per-site error term `1 / (6 * (N + 1))`
shrinks as the chain grows: at a longer chain it is
no larger, and it is always positive, so the
enclosures approach from a declared side and never
cross. -/
theorem per_site_error_mono {M N : Nat} (h : M ≤ N) :
    0 < 1 / (6 * ((N : Rat) + 1))
      ∧ 1 / (6 * ((N : Rat) + 1))
        ≤ 1 / (6 * ((M : Rat) + 1)) := by
  have hM := castSuccPos M
  have hN := castSuccPos N
  have hle : (M : Rat) + 1 ≤ (N : Rat) + 1 := by
    have h1 := castLe h; grind
  constructor
  · rw [Rat.lt_div_iff (by grind)]; grind
  · apply div_le_of_le_mul (by grind : (0:Rat)
      < 6 * ((N : Rat) + 1))
    rw [show (1 : Rat) / (6 * ((M : Rat) + 1))
        * (6 * ((N : Rat) + 1))
      = ((N : Rat) + 1) / ((M : Rat) + 1) by
      have hne : ((M : Rat) + 1) ≠ 0 := by grind
      grind]
    apply le_div_of_mul_le hM
    grind

/-- Main: large-`N` per-site enclosures with explicit
error terms. Mean frequency per site is exactly
`f0 / 2` and zero-point per site exactly `h * f0 / 4`
at every `N`; squared-frequency per site is below
`f0^2 / 3` by exactly `f0^2 / (6 * (N + 1))`;
dispersion per site is above `2 / 3` by exactly
`1 / (6 * (N + 1))`; both errors are positive and
shrink with `N`. These are finite-`N` enclosures,
not limit claims. -/
theorem per_site_limit_enclosures
    {h f0 : Rat} {M N : Nat}
    (hh : 0 < h) (hf0 : 0 < f0) (hN : 1 ≤ N)
    (hMN : M ≤ N) :
    modeSum (fun k => modeFreq f0 k N) N / N = f0 / 2
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        = f0 ^ 2 / 3
          - f0 ^ 2 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => dispersion k N) N / N
        = 2 / 3 + 1 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        < f0 ^ 2 / 3
      ∧ 2 / 3 < modeSum (fun k => dispersion k N) N / N
      ∧ 1 / (6 * ((N : Rat) + 1))
        ≤ 1 / (6 * ((M : Rat) + 1)) := by
  have hfreq : modeSum (fun k => modeFreq f0 k N) N / N
      = f0 / 2 := by
    rw [modeFreq_sum]
    have hNne : (N : Rat) ≠ 0 := by
      have h2 := castPos hN; grind
    grind
  have hzp := (zero_point_total_exact hh hf0 hN).2.1
  have hsq := modeFreqSq_per_site f0 hN
  have hdisp := dispersion_per_site hN
  have herr := per_site_error_mono hMN
  have hsqpos : (0 : Rat) < f0 ^ 2 := by
    have h2 := Rat.mul_pos hf0 hf0; grind
  have herrpos : 0 < f0 ^ 2 / (6 * ((N : Rat) + 1)) := by
    rw [Rat.lt_div_iff (by
      have h2 := castSuccPos N; grind)]
    grind
  refine ⟨hfreq, hzp, by rw [hsq]; grind, hdisp,
    by rw [hsq]; grind, by rw [hdisp]; grind, herr.2⟩

end

end LeanPool.LatticeModeSum
