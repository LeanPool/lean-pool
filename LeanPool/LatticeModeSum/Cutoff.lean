/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeModeSum.Thermo

/-!
# Lattice mode sums: cutoff dependence obstruction

Candidate model only. Claims only what Lean proves.

The normalized finite chain has enclosed per-site
quantities at every `N`. The unnormalized cutoff sum
does not: modes at fixed spacing `delta`, summed to
a cutoff `K` with no normalization, give exactly
`delta * K * (K + 1) / 2`, quadratic in the cutoff.
This module quantifies the obstruction: the sum
exceeds any declared bound once `K` passes an
explicit threshold, stays above it thereafter,
doubling the cutoff multiplies the sum by a factor
in `[3, 4)` approaching `4` with exact correction
`2 / (K + 1)`, each added mode costs more than the
last, and the zero-point cutoff total inherits the
same quadratic dependence. There is no
cutoff-independent finite value to read off; any
quoted cutoff total is a statement about the cutoff
as much as about the modes. Fitting the spacing to
hit a target total is always possible, hence no
evidence.

-/

namespace LeanPool.LatticeModeSum

public section

/-- The unnormalized cutoff frequency sum to cutoff
`K` at spacing `delta` is exactly
`delta * K * (K + 1) / 2`. -/
theorem cutoff_sum (delta : Rat) (K : Nat) :
    modeSum (fun k => cutoffFreq delta k) K
      = delta * K * (K + 1) / 2 := by
  have hcong : modeSum (fun k => cutoffFreq delta k) K
      = modeSum (fun k => delta * (k : Rat)) K := by
    apply modeSum_congr
    intro k _ _
    unfold cutoffFreq
    grind
  rw [hcong, modeSum_mul_const]
  have hpow : modeSum (fun k => (k : Rat)) K
      = sumPow 1 K := by
    rw [sumPow_eq_modeSum]
    apply modeSum_congr
    intro k _ _
    grind
  rw [hpow, sumPow_one]
  grind

/-- Adding one cutoff mode adds exactly
`delta * (K + 1)`, strictly more than the previous
increment: the marginal cost of raising the cutoff
grows without bound. -/
theorem cutoff_increment {delta : Rat} {K : Nat}
    (hdelta : 0 < delta) :
    modeSum (fun k => cutoffFreq delta k) (K + 1)
        - modeSum (fun k => cutoffFreq delta k) K
        = delta * (K + 1)
      ∧ delta * K < delta * (K + 1) := by
  rw [modeSum_increment]
  unfold cutoffFreq
  rw [castSucc]
  have h := Rat.mul_lt_mul_of_pos_left
    (show (K : Rat) < (K : Rat) + 1 by grind) hdelta
  exact ⟨by grind, by grind⟩

/-- Main: cutoff divergence, quantified. The cutoff
sum has the exact quadratic closed form; it exceeds
any declared bound `B` once the cutoff passes the
explicit threshold `2 * B / delta` (in rational
terms), and by monotonicity it stays above `B` at
every larger cutoff. Hence no finite
cutoff-independent total exists for the unnormalized
sum: for each bound there are cutoffs beyond it,
with the threshold stated exactly. -/
theorem cutoff_sum_exact_diverges
    {delta B : Rat} {K J : Nat}
    (hdelta : 0 < delta) (hK : 2 * B / delta < K)
    (hKJ : K ≤ J) :
    modeSum (fun k => cutoffFreq delta k) K
        = delta * K * (K + 1) / 2
      ∧ B < modeSum (fun k => cutoffFreq delta k) K
      ∧ B < modeSum (fun k => cutoffFreq delta k) J
      ∧ modeSum (fun k => cutoffFreq delta k) K
        ≤ modeSum (fun k => cutoffFreq delta k) J := by
  rw [cutoff_sum, cutoff_sum]
  have hBlt : B < delta * K * (K + 1) / 2 := by
    by_cases hB : B < 0
    · have hnn : (0 : Rat)
          ≤ delta * K * (K + 1) / 2 := by
        have h1 : (0 : Rat) ≤ delta * K :=
          Rat.mul_nonneg (by grind) (castNonneg K)
        have h2 : (0 : Rat) ≤ (K : Rat) + 1 := by
          have h3 := castNonneg K; grind
        have h4 := Rat.mul_nonneg h1 h2
        grind
      grind
    · have hKpos : (0 : Rat) < K := by
        rw [Rat.div_lt_iff hdelta] at hK
        have h1 : (0 : Rat) ≤ 2 * B := by grind
        have h2 : (0 : Rat) < delta * K := by grind
        by_cases hK0 : K = 0
        · rw [hK0] at h2
          have h3 : ((0 : Nat) : Rat) = 0 := by grind
          rw [h3] at h2
          grind
        · exact castPos (by grind)
      rw [Rat.div_lt_iff hdelta] at hK
      have h1 : delta * (K : Rat)
          ≤ delta * K * (K + 1) / 2 := by
        have h2 : (0 : Rat) ≤ delta * K :=
          Rat.mul_nonneg (by grind) (by grind)
        have hK1 : (1 : Rat) ≤ K := by
          have h4 := castLe (show 1 ≤ K by
            by_cases hK0 : K = 0
            · rw [hK0] at hKpos
              have h5 : ((0 : Nat) : Rat) = 0 := by grind
              rw [h5] at hKpos; grind
            · grind)
          have h5 : ((1 : Nat) : Rat) = 1 := by grind
          grind
        have h3 : (1 : Rat) ≤ ((K : Rat) + 1) / 2 := by
          grind
        have h6 := Rat.mul_le_mul_of_nonneg_left h3 h2
        grind
      have hsumpos : (0 : Rat)
          < delta * K * (K + 1) / 2 := by
        have h2 : (0 : Rat) < delta * K :=
          Rat.mul_pos hdelta hKpos
        grind
      grind
  have hmono : delta * K * (K + 1) / 2
      ≤ delta * J * (J + 1) / 2 := by
    have hKJ' := castLe hKJ
    have h1 : (0 : Rat) ≤ delta * K :=
      Rat.mul_nonneg (by grind) (castNonneg K)
    have h2 : delta * (K : Rat) ≤ delta * J :=
      Rat.mul_le_mul_of_nonneg_left hKJ' (by grind)
    have h3 : (K : Rat) + 1 ≤ (J : Rat) + 1 := by grind
    have h4 : delta * (K : Rat) * ((K : Rat) + 1)
        ≤ delta * J * ((J : Rat) + 1) := by
      have h5 := Rat.mul_le_mul_of_nonneg_right h2
        (show (0:Rat) ≤ (K : Rat) + 1 by
          have h6 := castNonneg K; grind)
      have h7 := Rat.mul_le_mul_of_nonneg_left h3
        (show (0:Rat) ≤ delta * J by
          exact Rat.mul_nonneg (by grind) (castNonneg J))
      grind
    grind
  exact ⟨by grind, hBlt, by grind, hmono⟩

/-- Main: cutoff doubling obstruction. Doubling the
cutoff multiplies the unnormalized sum by exactly
`4 - 2 / (K + 1)`, a factor in `[3, 4)` for
`K ≥ 1`; the increase on doubling is exactly
`delta * K * (3 * K + 1) / 2`, itself quadratic. A
total that nearly quadruples when the cutoff doubles
is cutoff-dominated, quantified exactly. -/
theorem cutoff_doubling_obstruction
    {delta : Rat} {K : Nat}
    (_hdelta : 0 < delta) (hK : 1 ≤ K) :
    modeSum (fun k => cutoffFreq delta k) (2 * K)
        = (4 - 2 / ((K : Rat) + 1))
          * modeSum (fun k => cutoffFreq delta k) K
      ∧ 3 ≤ 4 - 2 / ((K : Rat) + 1)
      ∧ 4 - 2 / ((K : Rat) + 1) < 4
      ∧ modeSum (fun k => cutoffFreq delta k) (2 * K)
          - modeSum (fun k => cutoffFreq delta k) K
        = delta * K * (3 * K + 1) / 2 := by
  rw [cutoff_sum, cutoff_sum]
  have hcast : (((2 * K : Nat)) : Rat) = 2 * K := by
    induction K with
    | zero => grind
    | succ j ih =>
      have h1 : (2 * (j + 1) : Nat) = 2 * j + 2 := by
        grind
      rw [h1, castAdd, castSucc]
      grind
  rw [hcast]
  have hKpos : (0 : Rat) < K := castPos hK
  have hne : ((K : Rat) + 1) ≠ 0 := by grind
  have hfrac : 0 < 2 / ((K : Rat) + 1) := by
    rw [Rat.lt_div_iff (by grind)]; grind
  have hfrac1 : 2 / ((K : Rat) + 1) ≤ 1 := by
    apply div_le_of_le_mul (by grind)
    have h1 : (1 : Rat) ≤ K := by
      have h2 := castLe hK
      have h3 : ((1 : Nat) : Rat) = 1 := by grind
      grind
    grind
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- The zero-point cutoff total inherits the quadratic
cutoff dependence exactly: `h * delta * K * (K + 1) / 4`.
Contrast the normalized chain, where zero-point per
site is exact and enclosed at every `N`. -/
theorem zero_point_cutoff (h delta : Rat) (K : Nat) :
    modeSum (fun k =>
        zeroPointMode h (cutoffFreq delta k)) K
      = h * delta * K * (K + 1) / 4 := by
  have hcong : modeSum (fun k =>
        zeroPointMode h (cutoffFreq delta k)) K
      = (h / 2)
        * modeSum (fun k => cutoffFreq delta k) K := by
    rw [← modeSum_mul_const]
    apply modeSum_congr
    intro k _ _
    unfold zeroPointMode
    grind
  rw [hcong, cutoff_sum]
  grind

/-- Anti-fitting for the cutoff: for any target total
and any nonzero cutoff, some spacing hits the target
exactly. A cutoff total matched by choosing the
spacing is evidence for nothing. -/
theorem cutoff_fitting_always_possible
    {target : Rat} {K : Nat} (hK : 1 ≤ K) :
    ∃ delta : Rat,
      modeSum (fun k => cutoffFreq delta k) K
        = target := by
  refine ⟨2 * target / (K * ((K : Rat) + 1)), ?_⟩
  rw [cutoff_sum]
  have hKpos : (0 : Rat) < K := castPos hK
  have hne : (K : Rat) * ((K : Rat) + 1) ≠ 0 := by
    have h := Rat.mul_pos hKpos (castSuccPos K)
    grind
  grind

end

end LeanPool.LatticeModeSum
