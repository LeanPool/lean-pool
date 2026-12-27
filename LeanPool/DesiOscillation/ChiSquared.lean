/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiOscillation.Beat

/-!
# Chi-squared: ordering, drift, penalty thresholds, separation

Candidate model only. The chi-squared values below are STATED fit
results declared as inputs; no DESI data are entered and no fit is
recomputed in Lean. What is proved: the list-level chi-squared
calculus (nonnegativity, additivity, scaling, perturbation and
separation bounds) that any data-level formalization must satisfy;
exact ordering and deltas for both stated versions of the DESI
fit; robustness of the ordering under the recorded drift; and the
penalty thresholds at which the two-frequency gain stops winning.

Chi-squared drift, stated plainly: the analysis record states
`3.75 / 5.07 / 11.39` (two-frequency / one-frequency / LCDM) while
the support note states `3.78 / 5.08 / 11.38`. Both orderings hold
and every delta moves by at most `0.04`, so the ordering claim is
drift-robust, but no exact delta is pinned until one rerun with
data and code named replaces both. The gain over the one-frequency
model is `1.32` for three extra parameters on eight points; under
any per-parameter penalty above `11/25` the penalized score
reverses, and at the AIC penalty `2` the two-frequency model has
the worst score of the three. That fence is a headline result,
not a footnote. Archive fences are likewise exact: five isotropic
BAO points alone prefer LCDM, and the growth check separates
nothing.
-/

namespace LeanPool.DesiOscillation

public section

/-- Chi-squared over residual pairs `(residual, sigma)`:
sum of `(residual / sigma)^2`. -/
@[expose] def chi2Pairs : List (Rat × Rat) → Rat
  | [] => 0
  | (r, s) :: rest => (r / s) * (r / s) + chi2Pairs rest

/-- Penalized score `chi2 + c * k` for `k` fitted parameters and
per-parameter penalty `c` (AIC is `c = 2`). -/
@[expose] def penaltyScore (c : Rat) (k : Nat) (chi2 : Rat) : Rat :=
  chi2 + c * k

/-! ## List chi-squared calculus -/

theorem chi2Pairs_nil : chi2Pairs [] = 0 := rfl

theorem chi2Pairs_cons (r s : Rat) (rest : List (Rat × Rat)) :
    chi2Pairs ((r, s) :: rest)
      = (r / s) * (r / s) + chi2Pairs rest := rfl

theorem chi2Pairs_nonneg : ∀ l : List (Rat × Rat), 0 ≤ chi2Pairs l
  | [] => by simp [chi2Pairs]
  | (r, s) :: rest => by
      have h1 := sq_nonneg (r / s)
      have h2 := chi2Pairs_nonneg rest
      simp [chi2Pairs]; grind

theorem chi2Pairs_append :
    ∀ l m : List (Rat × Rat),
      chi2Pairs (l ++ m) = chi2Pairs l + chi2Pairs m
  | [], m => by simp [chi2Pairs]; grind
  | (r, s) :: rest, m => by
      have h := chi2Pairs_append rest m
      simp [chi2Pairs]; grind

/-- Scaling every sigma by a nonzero constant scales the whole
chi-squared by the inverse square: stated chi-squared values are
only as fixed as the error model behind them. -/
theorem chi2Pairs_scale_sigma :
    ∀ (l : List (Rat × Rat)) (c : Rat), c ≠ 0 →
      chi2Pairs (l.map (fun p => (p.1, c * p.2)))
        = chi2Pairs l / (c * c)
  | [], c, _ => by simp [chi2Pairs]; grind
  | (r, s) :: rest, c, hc => by
      have h := chi2Pairs_scale_sigma rest c hc
      simp [chi2Pairs] at h ⊢
      grind

theorem chi2Pairs_scale_residual :
    ∀ (l : List (Rat × Rat)) (c : Rat),
      chi2Pairs (l.map (fun p => (c * p.1, p.2)))
        = (c * c) * chi2Pairs l
  | [], c => by simp [chi2Pairs]
  | (r, s) :: rest, c => by
      have h := chi2Pairs_scale_residual rest c
      simp [chi2Pairs] at h ⊢
      grind

theorem chi2Pairs_single (r s : Rat) :
    chi2Pairs [(r, s)] = (r / s) * (r / s) := by
  simp [chi2Pairs]; grind

/-- Chi-squared vanishes exactly when every residual vanishes
(sigmas nonzero): a perfect stated fit would force exact
residuals, which is why near-zero chi-squared on few points is a
parameter-count statement before it is a physics statement. -/
theorem chi2Pairs_eq_zero_iff :
    ∀ l : List (Rat × Rat),
      (∀ p ∈ l, p.2 ≠ 0) →
      (chi2Pairs l = 0 ↔ ∀ p ∈ l, p.1 = 0)
  | [], _ => by simp [chi2Pairs]
  | (r, s) :: rest, hs => by
      have hs0 : s ≠ 0 := hs (r, s) (by simp)
      have hrest := chi2Pairs_eq_zero_iff rest
        (fun p hp => hs p (by simp [hp]))
      have hnn1 := sq_nonneg (r / s)
      have hnn2 := chi2Pairs_nonneg rest
      simp [chi2Pairs] at hrest ⊢
      constructor
      · intro h
        constructor
        · have hsq : (r / s) * (r / s) = 0 := by grind
          rcases Rat.mul_eq_zero.mp hsq with h1 | h1 <;> grind
        · exact hrest.mp (by grind)
      · intro h
        have htail := hrest.mpr h.2
        grind

/-- Perturbation bound, term by term: shifting residuals by `e`
moves chi-squared by at most the sum of
`(2 * |r| * |e| + e^2) / sigma^2`. Small stated-value drift is
therefore bounded by residual-level drift; conversely a claimed
chi-squared improvement smaller than this bound for the actual
residual shifts is not distinguishable from drift. -/
theorem chi2Pairs_perturb_bound :
    ∀ l : List (Rat × Rat × Rat),
      absRat (chi2Pairs (l.map (fun p => (p.1 + p.2.1, p.2.2)))
          - chi2Pairs (l.map (fun p => (p.1, p.2.2))))
        ≤ (l.map (fun p =>
            (2 * absRat p.1 * absRat p.2.1 + p.2.1 * p.2.1)
              / (p.2.2 * p.2.2))).sum
  | [] => by
      have h0 : (0 : Rat) - 0 = 0 := by grind
      simp [chi2Pairs, h0, absRat_zero]
  | (r, e, s) :: rest => by
      have h := chi2Pairs_perturb_bound rest
      simp [chi2Pairs, List.map_cons, List.sum_cons] at h ⊢
      have hterm : absRat (((r + e) / s) * ((r + e) / s)
            - (r / s) * (r / s))
          ≤ (2 * absRat r * absRat e + e * e) / (s * s) := by
        by_cases hs : s = 0
        · subst hs
          have h0 : ((r + e) / 0) * ((r + e) / 0)
              - (r / 0) * (r / 0) = 0 := by grind
          rw [h0, absRat_zero]
          grind
        · have heq : ((r + e) / s) * ((r + e) / s)
                - (r / s) * (r / s)
              = (2 * r * e + e * e) / (s * s) := by grind
          rw [heq, absRat_div]
          have hnum : absRat (2 * r * e + e * e)
              ≤ 2 * absRat r * absRat e + e * e := by
            have h1 := absRat_triangle (2 * r * e) (e * e)
            rw [absRat_mul, absRat_mul] at h1
            have h2 : absRat (2:Rat) = 2 := absRat_of_nonneg (by grind)
            have h3 : absRat (e * e) = e * e :=
              absRat_of_nonneg (sq_nonneg e)
            grind
          have hden : absRat (s * s) = s * s :=
            absRat_of_nonneg (sq_nonneg s)
          rw [hden]
          by_cases hpos : 0 < s * s
          · have hinv : (0:Rat) ≤ (s * s)⁻¹ := by
              have := Rat.inv_pos.mpr hpos; grind
            have hmul := Rat.mul_le_mul_of_nonneg_left hnum hinv
            grind
          · have hsq := sq_nonneg s
            have : s * s = 0 := by grind
            rcases Rat.mul_eq_zero.mp this with h1 | h1 <;> grind
      have htri := absRat_triangle
        (((r + e) / s) * ((r + e) / s) - (r / s) * (r / s))
        (chi2Pairs (rest.map (fun p => (p.1 + p.2.1, p.2.2)))
          - chi2Pairs (rest.map (fun p => (p.1, p.2.2))))
      grind

/-- Separation bound: for two models with residuals `ra, rb` on
the same points, the squared prediction separation
`sum ((ra - rb) / sigma)^2` is at most twice the sum of the two
chi-squared values. If both models fit within `T`, their
predictions cannot be separated by more than `4 * T` in this
metric; distinguishability has an exact price. -/
theorem chi2Pairs_separation_bound :
    ∀ l : List (Rat × Rat × Rat),
      chi2Pairs (l.map (fun p => (p.1 - p.2.1, p.2.2)))
        ≤ 2 * (chi2Pairs (l.map (fun p => (p.1, p.2.2)))
          + chi2Pairs (l.map (fun p => (p.2.1, p.2.2))))
  | [] => by simp [chi2Pairs]; grind
  | (ra, rb, s) :: rest => by
      have h := chi2Pairs_separation_bound rest
      simp [chi2Pairs, List.map_cons] at h ⊢
      by_cases hs : s = 0
      · subst hs
        have h0 : ∀ x : Rat, x / 0 = 0 := fun x => by grind
        simp [h0] at h ⊢
        grind
      · have hterm : ((ra - rb) / s) * ((ra - rb) / s)
            ≤ 2 * ((ra / s) * (ra / s) + (rb / s) * (rb / s)) := by
          have hsq := sq_sub_le_two_add (ra / s) (rb / s)
          have he : (ra - rb) / s = ra / s - rb / s := by grind
          rw [he]; grind
        grind

theorem separation_forces_large_chi2 {l : List (Rat × Rat × Rat)}
    {t : Rat}
    (hsep : 4 * t < chi2Pairs (l.map (fun p => (p.1 - p.2.1, p.2.2)))) :
    t < chi2Pairs (l.map (fun p => (p.1, p.2.2)))
      ∨ t < chi2Pairs (l.map (fun p => (p.2.1, p.2.2))) := by
  have h := chi2Pairs_separation_bound l
  by_cases h1 : t < chi2Pairs (l.map (fun p => (p.1, p.2.2)))
  · exact Or.inl h1
  · right; grind

/-! ## Stated DESI fit: both versions, exact -/

theorem chi2_ordering_analysis :
    (375 / 100 : Rat) < 507 / 100 ∧ (507 / 100 : Rat) < 1139 / 100 := by
  constructor <;> grind

theorem chi2_ordering_support :
    (378 / 100 : Rat) < 508 / 100 ∧ (508 / 100 : Rat) < 1138 / 100 := by
  constructor <;> grind

theorem chi2_deltas_analysis :
    (375 / 100 : Rat) - 1139 / 100 = -764 / 100
      ∧ (375 / 100 : Rat) - 507 / 100 = -132 / 100 := by
  constructor <;> grind

theorem chi2_deltas_support :
    (378 / 100 : Rat) - 1138 / 100 = -760 / 100
      ∧ (378 / 100 : Rat) - 508 / 100 = -130 / 100 := by
  constructor <;> grind

/-- Drift magnitudes: every stated value moves by at most `0.03`
between versions and every delta by at most `0.04`. The ordering
gaps (`1.30` and `6.30` at their smallest) dwarf the drift, which
is exactly why the ordering survives and the exact deltas do not
need to be believed beyond two decimals. -/
theorem chi2_drift_bounds :
    absRat ((378 / 100 : Rat) - 375 / 100) ≤ 3 / 100
      ∧ absRat ((508 / 100 : Rat) - 507 / 100) ≤ 3 / 100
      ∧ absRat ((1138 / 100 : Rat) - 1139 / 100) ≤ 3 / 100
      ∧ absRat (((378 / 100 : Rat) - 1138 / 100)
          - (375 / 100 - 1139 / 100)) ≤ 4 / 100
      ∧ absRat (((378 / 100 : Rat) - 508 / 100)
          - (375 / 100 - 507 / 100)) ≤ 4 / 100 := by
  simp [absRat]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- General robustness: an ordering with gap above `2 * d`
survives perturbations of both sides by at most `d`. Applied to
the stated gaps and drift, the DESI ordering is robust; applied
to a future near-tie, it says exactly when ordering claims stop
being meaningful. -/
theorem ordering_robust_of_gap {a b a' b' d : Rat}
    (hgap : a + 2 * d < b)
    (ha : absRat (a' - a) ≤ d) (hb : absRat (b' - b) ≤ d) :
    a' < b' := by
  have h1 := absRat_le_iff.mp ha
  have h2 := absRat_le_iff.mp hb
  grind

theorem chi2_ordering_drift_robust :
    (378 / 100 : Rat) < 508 / 100 ∧ (378 / 100 : Rat) < 1138 / 100 := by
  constructor
  · exact ordering_robust_of_gap (a := 375 / 100) (b := 507 / 100)
      (d := 3 / 100) (by grind)
      (by simp [absRat]; grind) (by simp [absRat]; grind)
  · exact ordering_robust_of_gap (a := 375 / 100) (b := 1139 / 100)
      (d := 3 / 100) (by grind)
      (by simp [absRat]; grind) (by simp [absRat]; grind)

/-! ## Degrees of freedom and penalty thresholds -/

theorem dof_arithmetic :
    8 - 6 = 2 ∧ 8 - 3 = 5 ∧ 8 - 0 = 8 := by
  refine ⟨by grind, by grind, by grind⟩

theorem reduced_chi2_analysis :
    (375 / 100 : Rat) / 2 = 15 / 8
      ∧ (507 / 100 : Rat) / 5 = 507 / 500
      ∧ (1139 / 100 : Rat) / 8 = 1139 / 800
      ∧ (507 / 100 : Rat) / 5 < (1139 / 100 : Rat) / 8
      ∧ (1139 / 100 : Rat) / 8 < (375 / 100 : Rat) / 2 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Reduced chi-squared already reverses the headline: per degree
of freedom the two-frequency fit is the worst of the three
(`1.875` against `1.014` and `1.424`). Lowest raw chi-squared and
best reduced chi-squared are different claims; only the first is
available here. -/
theorem gain_per_extra_parameter :
    (132 / 100 : Rat) / 3 = 11 / 25 ∧ (11 / 25 : Rat) < 1 / 2
      ∧ (764 / 100 : Rat) / 6 = 191 / 150 := by
  refine ⟨by grind, by grind, by grind⟩

/-- Exact penalty thresholds: the two-frequency penalized score
beats the one-frequency score iff the per-parameter penalty is
below `11/25 = 0.44`, and beats LCDM iff below `191/150 = 1.27`.
Any standard penalty (AIC `2`, BIC above `2` at eight points)
reverses both comparisons. -/
theorem penalty_threshold_one_frequency {c : Rat} :
    penaltyScore c 6 (375 / 100) < penaltyScore c 3 (507 / 100)
      ↔ c < 11 / 25 := by
  simp [penaltyScore]
  constructor <;> intro h <;> grind

theorem penalty_threshold_lcdm {c : Rat} :
    penaltyScore c 6 (375 / 100) < penaltyScore c 0 (1139 / 100)
      ↔ c < 191 / 150 := by
  simp [penaltyScore]
  constructor <;> intro h <;> grind

theorem aic_reversal :
    penaltyScore 2 6 (375 / 100) = 63 / 4
      ∧ penaltyScore 2 3 (507 / 100) = 1107 / 100
      ∧ penaltyScore 2 0 (1139 / 100) = 1139 / 100
      ∧ penaltyScore 2 3 (507 / 100)
        < penaltyScore 2 0 (1139 / 100)
      ∧ penaltyScore 2 0 (1139 / 100)
        < penaltyScore 2 6 (375 / 100) := by
  simp [penaltyScore]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem penalty_reversal_of_ge_two {c : Rat} (hc : 2 ≤ c) :
    penaltyScore c 3 (507 / 100) < penaltyScore c 6 (375 / 100)
      ∧ penaltyScore c 0 (1139 / 100)
        < penaltyScore c 6 (375 / 100) := by
  simp [penaltyScore]
  constructor <;> grind

/-- Support-note values give the same verdict with slightly moved
thresholds (`13/30` and `19/15`): the penalty reversal is not an
artifact of which drifted version is quoted. -/
theorem penalty_thresholds_support {c : Rat} :
    (penaltyScore c 6 (378 / 100) < penaltyScore c 3 (508 / 100)
      ↔ c < 13 / 30)
    ∧ (penaltyScore c 6 (378 / 100) < penaltyScore c 0 (1138 / 100)
      ↔ c < 19 / 15) := by
  simp [penaltyScore]
  constructor <;> constructor <;> intro h <;> grind

/-! ## Archive and growth fences, exact as stated -/

/-- Five isotropic BAO archive points alone prefer LCDM
(`1.89`) over both fixed oscillatory variants (`3.13`, `9.16`).
They do not independently confirm the oscillation; any combined
claim must carry this subset verdict with it. -/
theorem bao_isotropic_prefers_lcdm :
    (189 / 100 : Rat) < 313 / 100 ∧ (313 / 100 : Rat) < 916 / 100
      ∧ (916 / 100 : Rat) - 189 / 100 = 727 / 100 := by
  refine ⟨by grind, by grind, by grind⟩

/-- Growth check separates nothing: all stated models return
`8.55`. A tie is not support for any of them. -/
theorem growth_tie :
    (855 / 100 : Rat) = 855 / 100
      ∧ ¬ (855 / 100 : Rat) < 855 / 100 := by
  constructor <;> grind

/-- Historical H55 fixed checks are mixed: the full fixed variant
(`30.29`) beats LCDM (`45.81`) and the one-frequency fixed variant
(`39.07`), while the DESI-fixed variant (`41.85`) sits between.
Dataset choice moves the verdict; that is the fence. -/
theorem h55_fixed_ordering :
    (3029 / 100 : Rat) < 3907 / 100 ∧ (3907 / 100 : Rat) < 4185 / 100
      ∧ (4185 / 100 : Rat) < 4581 / 100 := by
  refine ⟨by grind, by grind, by grind⟩

theorem sn_fixed_ordering :
    (1512 / 100 : Rat) < 1706 / 100 ∧ (1706 / 100 : Rat) < 1710 / 100
      ∧ (1710 / 100 : Rat) < 1974 / 100
      ∧ (1710 / 100 : Rat) - 1706 / 100 = 4 / 100 := by
  refine ⟨by grind, by grind, by grind, by grind⟩

end

end LeanPool.DesiOscillation
