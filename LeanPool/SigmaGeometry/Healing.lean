/-
Copyright (c) 2026 SigmaGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SigmaGeometry.Obstruction
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Real healing-length enclosures and conditional sigma readout

Exact endpoint squares enclose the real candidate and tangent roots under
the declared model. Scaling transfers the enclosures to the readouts. Their
physical interpretation depends on identifying a healing length with the
appropriate root and adopting the stated scaling coefficient.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Candidate healing length as a real number: `sqrt (6 / 19)`.
Declared candidate, not derived. -/
@[expose] noncomputable def xiCandidateReal : ℝ := Real.sqrt (6 / 19)

/-- Tangent (sector) healing length as a real number:
`sqrt (12 / 361)`. This is the root of the tangent ratio. -/
@[expose] noncomputable def xiTangentReal : ℝ := Real.sqrt (12 / 361)

/-- Conditional sigma readout over the reals, in units of `10^-12`
under the declared coefficient convention: `855 * xi`, meaningful
only once a healing length `xi` is supplied and identified. -/
@[expose] noncomputable def sigmaScaledReal (xi : ℝ) : ℝ := 855 * xi

/-- Real healing length for the declared candidate ratio. -/
noncomputable abbrev candidateHealingLength : ℝ := xiCandidateReal
/-- Real healing length for the declared tangent ratio. -/
noncomputable abbrev tangentHealingLength : ℝ := xiTangentReal
/-- Readout at the given healing length under the declared scale. -/
noncomputable abbrev sigmaReadout (xi : ℝ) : ℝ := sigmaScaledReal xi

private theorem sigmaScaledReal_strictMono : StrictMono sigmaScaledReal :=
  fun _ _ h => mul_lt_mul_of_pos_left h (by norm_num)

/-! ## Endpoint square certificates (rational, non-vacuous) -/

/-- Candidate endpoint squares straddle `6 / 19`:
`0.5619^2 < 6 / 19 < 0.5620^2`. -/
theorem xi_bounds_sq :
    (5619 / 10000 : Rat) * (5619 / 10000) < xiSqCandidate
      ∧ xiSqCandidate < (5620 / 10000 : Rat) * (5620 / 10000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Candidate endpoint squares to five decimals. -/
theorem xi_bounds_sq_fine :
    (56195 / 100000 : Rat) * (56195 / 100000) < xiSqCandidate
      ∧ xiSqCandidate
        < (56196 / 100000 : Rat) * (56196 / 100000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Tangent endpoint squares straddle `12 / 361`:
`0.1823^2 < 12 / 361 < 0.1824^2`. -/
theorem tangent_xi_bounds_sq :
    (1823 / 10000 : Rat) * (1823 / 10000) < tangentRatio
      ∧ tangentRatio < (1824 / 10000 : Rat) * (1824 / 10000) := by
  simp [tangentRatio]
  constructor <;> grind

/-- Tangent endpoint squares to five decimals. -/
theorem tangent_xi_bounds_sq_fine :
    (18232 / 100000 : Rat) * (18232 / 100000) < tangentRatio
      ∧ tangentRatio
        < (18233 / 100000 : Rat) * (18233 / 100000) := by
  simp [tangentRatio]
  constructor <;> grind

/-! ## Real sqrt enclosures -/

private theorem sqrt_interval {lo value hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 < hi) (hLower : lo ^ 2 < value) (hUpper : value < hi ^ 2) :
    lo < Real.sqrt value ∧ Real.sqrt value < hi :=
  ⟨(Real.lt_sqrt hlo).mpr hLower, (Real.sqrt_lt' hhi).mpr hUpper⟩

theorem xiCandidateReal_bounds :
    5619 / 10000 < xiCandidateReal ∧ xiCandidateReal < 5620 / 10000 :=
  sqrt_interval (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem xiTangentReal_bounds :
    1823 / 10000 < xiTangentReal ∧ xiTangentReal < 1824 / 10000 :=
  sqrt_interval (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Both real healing-length enclosures together: candidate
`sqrt (6 / 19)` in `(5619 / 10000, 5620 / 10000)` and tangent
`sqrt (12 / 361)` in `(1823 / 10000, 1824 / 10000)`. -/
theorem xi_real_enclosures :
    (5619 / 10000 < xiCandidateReal
      ∧ xiCandidateReal < 5620 / 10000)
    ∧ (1823 / 10000 < xiTangentReal
      ∧ xiTangentReal < 1824 / 10000) :=
  ⟨xiCandidateReal_bounds, xiTangentReal_bounds⟩

theorem xiCandidateReal_pos : 0 < xiCandidateReal := by
  have h := xiCandidateReal_bounds.1
  norm_num at h ⊢
  linarith

theorem xiTangentReal_pos : 0 < xiTangentReal := by
  have h := xiTangentReal_bounds.1
  norm_num at h ⊢
  linarith

theorem xiCandidateReal_sq : xiCandidateReal ^ 2 = 6 / 19 := by
  unfold xiCandidateReal
  rw [Real.sq_sqrt (by norm_num)]

theorem xiTangentReal_sq : xiTangentReal ^ 2 = 12 / 361 := by
  unfold xiTangentReal
  rw [Real.sq_sqrt (by norm_num)]

/-- Candidate real healing length exceeds the tangent one; the
enclosure intervals are disjoint, `1824 / 10000 < 5619 / 10000`. -/
theorem xiTangentReal_lt_xiCandidateReal :
    xiTangentReal < xiCandidateReal := by
  have hT := xiTangentReal_bounds.2
  have hC := xiCandidateReal_bounds.1
  have hgap : (1824 / 10000 : ℝ) < 5619 / 10000 := by norm_num
  linarith

/-- Uniqueness over the reals: a nonnegative real length is
determined by its square, so candidate and tangent lengths cannot
be confused by a branch choice. -/
theorem healing_length_unique_real {xi eta : ℝ}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (h : xi ^ 2 = eta ^ 2) : xi = eta :=
  (pow_left_inj₀ hxi heta (by decide : (2 : ℕ) ≠ 0)).mp h

theorem healing_length_ratio : xiCandidateReal / xiTangentReal = Real.sqrt (19 / 2) := by
  unfold xiCandidateReal xiTangentReal
  rw [← Real.sqrt_div (by norm_num)]
  norm_num

/-- Length-ratio enclosure over the reals: `sqrt (19 / 2)`, the
candidate-to-tangent length ratio, lies between `308 / 100` and
`309 / 100`. -/
theorem length_ratio_real_bounds :
    308 / 100 < Real.sqrt (19 / 2)
      ∧ Real.sqrt (19 / 2) < 309 / 100 :=
  sqrt_interval (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definition fence: the discrete decay length on record,
`0.6240377321266803`, is separated from the continuum candidate
`sqrt (6 / 19) < 5620 / 10000 < 6240 / 10000`. They are different
numbers; a derivation must say which it produces. -/
theorem discrete_above_candidate_real :
    xiCandidateReal < 6240 / 10000 := by
  have h := xiCandidateReal_bounds.2
  have hgap : (5620 / 10000 : ℝ) < 6240 / 10000 := by norm_num
  linarith

theorem discrete_continuum_separated :
    (5620 / 10000 : Rat) < 6240 / 10000 := by grind

/-! ## Conditional sigma readout

Sigma intervals are conditional on the identification of the
healing length. The tangent (sector) conditional readout is the
smaller one; the candidate readout would require the un-derived
site-count normalization. -/

/-- Conditional sigma comparison: IF `xiT` is the tangent real
healing length and `xiC` is the candidate real healing length,
THEN the scaled sigma readout of `xiT` is below that of `xiC`,
with disjoint explicit intervals. Sigma itself is not derived;
the identifications and the coefficient are the hypotheses. -/
theorem sigma_conditional_sector_below_candidate {xiT xiC : ℝ}
    (hT : xiT = xiTangentReal) (hC : xiC = xiCandidateReal) :
    sigmaScaledReal xiT < sigmaScaledReal xiC
      ∧ 855 * (1823 / 10000) < sigmaScaledReal xiT
      ∧ sigmaScaledReal xiT < 855 * (1824 / 10000)
      ∧ 855 * (5619 / 10000) < sigmaScaledReal xiC
      ∧ sigmaScaledReal xiC < 855 * (5620 / 10000) := by
  subst hT
  subst hC
  obtain ⟨hT1, hT2⟩ := xiTangentReal_bounds
  obtain ⟨hC1, hC2⟩ := xiCandidateReal_bounds
  exact ⟨sigmaScaledReal_strictMono xiTangentReal_lt_xiCandidateReal,
    sigmaScaledReal_strictMono hT1, sigmaScaledReal_strictMono hT2,
    sigmaScaledReal_strictMono hC1, sigmaScaledReal_strictMono hC2⟩

/-- Conditional candidate sigma interval, as a corollary: only
under the identification `xi = sqrt (6 / 19)`. -/
theorem sigma_candidate_interval_real {xi : ℝ}
    (h : xi = xiCandidateReal) :
    855 * (5619 / 10000) < sigmaScaledReal xi
      ∧ sigmaScaledReal xi < 855 * (5620 / 10000) := by
  have hmain :=
    sigma_conditional_sector_below_candidate rfl h
  exact ⟨hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Conditional tangent sigma interval, as a corollary: only
under the identification `xi = sqrt (12 / 361)`. -/
theorem sigma_tangent_interval_real {xi : ℝ}
    (h : xi = xiTangentReal) :
    855 * (1823 / 10000) < sigmaScaledReal xi
      ∧ sigmaScaledReal xi < 855 * (1824 / 10000) := by
  have hmain :=
    sigma_conditional_sector_below_candidate h rfl
  exact ⟨hmain.2.1, hmain.2.2.1⟩

theorem sigma_intervals_disjoint_real :
    855 * (1824 / 10000 : ℝ) < 855 * (5619 / 10000) := by
  norm_num

/-- The conditional readout determines `xi` uniquely, so a
measured sigma would pin the healing length with no ambiguity;
conversely no sigma value can be claimed without an `xi`. -/
theorem xi_of_sigmaScaledReal {xi eta : ℝ}
    (h : sigmaScaledReal xi = sigmaScaledReal eta) : xi = eta := by
  unfold sigmaScaledReal at h
  linarith

/-! ## Healing width against a spacing (real, conditional) -/

theorem healing_width_bounds_real {xi a : ℝ}
    (hxi1 : 5619 / 10000 < xi) (hxi2 : xi < 5620 / 10000)
    (ha1 : 128 / 100 < a) (ha2 : a < 129 / 100) :
    (5619 / 10000) * (128 / 100) < xi * a
      ∧ xi * a < (5620 / 10000) * (129 / 100) := by
  have hxi0 : (0 : ℝ) ≤ xi := by
    have h : (0 : ℝ) < 5619 / 10000 := by norm_num
    linarith
  have ha0 : (0 : ℝ) ≤ a := by
    have h : (0 : ℝ) < 128 / 100 := by norm_num
    linarith
  constructor
  · exact mul_lt_mul'' hxi1 ha1 (by norm_num) (by norm_num)
  · exact mul_lt_mul'' hxi2 ha2 hxi0 ha0

theorem healing_width_lt_spacing_real {xi a : ℝ}
    (hxi : xi < 1) (ha : 0 < a) : xi * a < a :=
  mul_lt_of_lt_one_left ha hxi

theorem healing_width_pos_real {xi a : ℝ}
    (hxi : 0 < xi) (ha : 0 < a) : 0 < xi * a :=
  mul_pos hxi ha

/-- Threshold form over the reals: a nonnegative length
undershoots the candidate exactly when its square undershoots
`6 / 19`. Any claimed healing length can be tested against the
candidate by squaring alone. -/
theorem xi_lt_candidate_iff_sq_real {xi : ℝ} (hxi : 0 ≤ xi) :
    xi < xiCandidateReal ↔ xi ^ 2 < 6 / 19 := by
  unfold xiCandidateReal
  exact Real.lt_sqrt hxi

theorem xi_gt_candidate_iff_sq_real {xi : ℝ} (hxi : 0 < xi) :
    xiCandidateReal < xi ↔ 6 / 19 < xi ^ 2 := by
  unfold xiCandidateReal
  exact Real.sqrt_lt' hxi

/-! ## Enclosures from supplied real squares -/

private theorem interval_of_square_eq {lo xi hi value : ℝ}
    (hxi : 0 ≤ xi) (h : xi * xi = value) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hLower : lo ^ 2 < value) (hUpper : value < hi ^ 2) :
    lo < xi ∧ xi < hi := by
  have hSquare : xi ^ 2 = value := by simpa only [pow_two] using h
  exact ⟨(sq_lt_sq₀ hlo hxi).mp (by rwa [hSquare]),
    (sq_lt_sq₀ hxi hhi).mp (by rwa [hSquare])⟩

theorem xi_bounds_of_sq_eq {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    5619 / 10000 < xi ∧ xi < 5620 / 10000 :=
  interval_of_square_eq hxi h (by norm_num) (by norm_num)
    (by norm_num [xiSqCandidate]) (by norm_num [xiSqCandidate])

theorem tangent_xi_bounds_of_sq_eq {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (tangentRatio : ℝ)) :
    1823 / 10000 < xi ∧ xi < 1824 / 10000 :=
  interval_of_square_eq hxi h (by norm_num) (by norm_num)
    (by norm_num [tangentRatio]) (by norm_num [tangentRatio])

theorem healing_length_unique {xi eta : Rat}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (h : xi * xi = eta * eta) : xi = eta :=
  eq_of_sq_eq_sq_nonneg hxi heta h

theorem tangent_xi_lt_candidate_xi {xiT xiC : ℝ}
    (hT : 0 ≤ xiT) (hC : 0 ≤ xiC)
    (hTeq : xiT * xiT = (tangentRatio : ℝ))
    (hCeq : xiC * xiC = (xiSqCandidate : ℝ)) :
    xiT < xiC := by
  have hGap : (1824 / 10000 : ℝ) < 5619 / 10000 := by norm_num
  exact (tangent_xi_bounds_of_sq_eq hT hTeq).2.trans
    (hGap.trans (xi_bounds_of_sq_eq hC hCeq).1)

theorem length_ratio_bounds_sq :
    (308 / 100 : Rat) * (308 / 100) < 19 / 2
      ∧ (19 : Rat) / 2 < (309 / 100) * (309 / 100) := by
  constructor <;> grind

theorem length_ratio_bounds {ratio : ℝ} (hRatio : 0 ≤ ratio)
    (h : ratio * ratio = 19 / 2) :
    308 / 100 < ratio ∧ ratio < 309 / 100 :=
  interval_of_square_eq hRatio h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem discrete_above_candidate_xi {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    xi < 6240 / 10000 :=
  (xi_bounds_of_sq_eq hxi h).2.trans (by norm_num)

theorem sigma_interval_of_xi_bounds {xi : ℝ}
    (h1 : 5619 / 10000 < xi) (h2 : xi < 5620 / 10000) :
    855 * (5619 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (5620 / 10000) :=
  ⟨sigmaScaledReal_strictMono h1, sigmaScaledReal_strictMono h2⟩

theorem sigma_candidate_interval {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    855 * (5619 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (5620 / 10000) := by
  obtain ⟨h1, h2⟩ := xi_bounds_of_sq_eq hxi h
  exact sigma_interval_of_xi_bounds h1 h2

theorem sigma_tangent_interval {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (tangentRatio : ℝ)) :
    855 * (1823 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (1824 / 10000) := by
  obtain ⟨h1, h2⟩ := tangent_xi_bounds_of_sq_eq hxi h
  exact ⟨sigmaScaledReal_strictMono h1, sigmaScaledReal_strictMono h2⟩

theorem sigma_intervals_disjoint :
    855 * (1824 / 10000 : Rat) < 855 * (5619 / 10000) := by grind

theorem xi_of_sigmaScaled {xi eta : Rat}
    (h : sigmaScaled xi = sigmaScaled eta) : xi = eta :=
  sigmaScaled_injective h

theorem xi_lt_candidate_iff_sq {xi eta : ℝ}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = (xiSqCandidate : ℝ)) :
    xi < eta ↔ xi * xi < (xiSqCandidate : ℝ) := by
  simpa only [pow_two, hetaSq] using (sq_lt_sq₀ hxi heta).symm

theorem xi_gt_candidate_iff_sq {xi eta : ℝ}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = (xiSqCandidate : ℝ)) :
    eta < xi ↔ (xiSqCandidate : ℝ) < xi * xi := by
  simpa only [pow_two, hetaSq] using (sq_lt_sq₀ heta hxi).symm

theorem candidate_healing_length_bounds :
    5619 / 10000 < candidateHealingLength ∧ candidateHealingLength < 5620 / 10000 :=
  xiCandidateReal_bounds

theorem tangent_healing_length_bounds :
    1823 / 10000 < tangentHealingLength ∧ tangentHealingLength < 1824 / 10000 :=
  xiTangentReal_bounds

theorem sigma_sector_below_candidate :
    sigmaReadout tangentHealingLength < sigmaReadout candidateHealingLength :=
  (sigma_conditional_sector_below_candidate rfl rfl).1

theorem healing_width_bounds {xi a : ℝ}
    (hxi1 : 5619 / 10000 < xi) (hxi2 : xi < 5620 / 10000)
    (ha1 : 128 / 100 < a) (ha2 : a < 129 / 100) :
    (5619 / 10000) * (128 / 100) < xi * a ∧ xi * a < (5620 / 10000) * (129 / 100) :=
  healing_width_bounds_real hxi1 hxi2 ha1 ha2

theorem healing_width_lt_spacing {xi a : ℝ} (hxi : xi < 1) (ha : 0 < a) : xi * a < a :=
  healing_width_lt_spacing_real hxi ha

theorem healing_width_pos {xi a : ℝ} (hxi : 0 < xi) (ha : 0 < a) : 0 < xi * a :=
  healing_width_pos_real hxi ha

end

end LeanPool.SigmaGeometry
