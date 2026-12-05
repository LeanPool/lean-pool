/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalAffinity
public import LeanPool.WeightedClockIdentifiability.RankOneClocks
public import LeanPool.WeightedClockIdentifiability.PositiveResponse

/-! Physical return clocks and hidden rates from the common Green matrix and
the actually measured star rank-one entries. Clock normalization is explicit;
the observation-to-common-Green step and full injection/dilution composition
remain separate. Only the reference signal is required to be nonzero. -/

@[expose] public section

namespace CXS6106n.PhysicalClocks
open Matrix PhysicalAffinity
open CXS61 PhysicalRankOne
noncomputable section
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem return_clock_relation (r : H → ℝ) (k : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hk : ∀ i j, i ≠ j → 0 ≤ k i j) :
    returnTime (PrincipalInverse.killedMatrix r k) ᵥ* (green r k)⁻¹ =
      fun i => 1 / r i := by
  let S := PrincipalInverse.killedMatrix r k
  have hS := PrincipalInverse.killedMatrix_isUnit r k hr hk
  have hq : returnTime S = (fun _ : H => (1 : ℝ)) ᵥ* S⁻¹ := by
    ext i; simp [returnTime, Matrix.vecMul, dotProduct]
  rw [hq, green, CliqueTreeInverse.killedMatrix_star_inverse r k hr hk,
    return_diagonal_inverse r hr, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.diagonal, mul_ite, one_div]

theorem normalized_hidden_dynamics_unique (r r' : H → ℝ)
    (k k' : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (hk : ∀ i j, i ≠ j → 0 ≤ k i j) (hk' : ∀ i j, i ≠ j → 0 ≤ k' i j)
    (hG : green r k = green r' k') (root : H) (hn : r root = 1) (hn' : r' root = 1)
    (c : ℝ) (hs : ∀ i, returnTime (PrincipalInverse.killedMatrix r' k') i =
      c * returnTime (PrincipalInverse.killedMatrix r k) i) :
    r' = r ∧ ∀ i j, i ≠ j → k' i j = k i j := by
  let Q := returnTime (PrincipalInverse.killedMatrix r k)
  let Q' := returnTime (PrincipalInverse.killedMatrix r' k')
  let P : Matrix H H ℝ := (green r k)⁻¹
  have hclock := return_clock_relation r k hr hk
  have hclock' := return_clock_relation r' k' hr' hk'
  rw [← hG] at hclock'
  have hz : (Q ᵥ* P) root = 1 := by simpa [Q,P,hn] using congrFun hclock root
  have hz' : (Q' ᵥ* P) root = 1 := by simpa [Q',P,hn'] using congrFun hclock' root
  obtain ⟨_,hQ,_⟩ := RankOneClocks.normalized_clock_unique P Q Q' c hs root hz hz'
  have hrr : r' = r := by
    ext i
    have hh : 1 / r' i = 1 / r i := by
      rw [← congrFun hclock' i, ← congrFun hclock i]
      exact congrFun (congrArg (fun q => q ᵥ* P) hQ) i
    exact inv_injective (by simpa only [one_div] using hh)
  refine ⟨hrr, ?_⟩
  intro i j hij
  rw [rate_from_precision r' k' hr' hk' i j hij, rate_from_precision r k hr hk i j hij,
    ← hG,hrr]

/-- The star-model transfer coefficient matrix `A`. -/
def starA (r a : H → ℝ) (k : Matrix H H ℝ) : Matrix H H ℝ :=
  let S := PrincipalInverse.killedMatrix r k
  fromCols (column (fun i => -a i)) (diagonal r) * (normalizationMatrix S a)⁻¹ *
    fromRows (0 : Matrix Unit H ℝ) (1 : Matrix H H ℝ)

/-- The difference between the star transfer matrix and the scaled Green matrix. -/
def delta (r a : H → ℝ) (k : Matrix H H ℝ) : Matrix H H ℝ := starA r a k - green r k

theorem actual_delta_entry (r a : H → ℝ) (k : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hk : ∀ i j, i ≠ j → 0 ≤ k i j) (ha : ∀ i, 0 < a i)
    (i j : H) :
    delta r a k i j = (normalizer (PrincipalInverse.killedMatrix r k) a)⁻¹ *
      ((1 - green r k) *ᵥ a) i * returnTime (PrincipalInverse.killedMatrix r k) j := by
  have hS := PrincipalInverse.killedMatrix_isUnit r k hr hk
  have ht : 0 < normalizer (PrincipalInverse.killedMatrix r k) a :=
    PhysicalStationarity.occupationDenominator_pos r k a hr hk (fun i => le_of_lt (ha i))
  have hh := star_difference_rank_one (PrincipalInverse.killedMatrix r k) a r hS (ne_of_gt ht)
  simpa only [starA, delta, green, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    mul_assoc] using
    congrArg (fun M : Matrix H H ℝ => M i j) hh

/-- Actual partial star-transfer agreement fixes all normalized hidden dynamics
against positive competitors; nonzero-signal conditions apply only to the true
model. Equality of G0 remains the sparse observation-completion prerequisite. -/
theorem measured_star_signals_fix_normalized_hidden_dynamics
    (G : SimpleGraph H) (root : H) (hconn : ∀ i j, G.Reachable i j)
    (r r' a a' : H → ℝ) (k k' : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (hk : ∀ i j, i ≠ j → 0 ≤ k i j) (hk' : ∀ i j, i ≠ j → 0 ≤ k' i j)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
    (hG : green r k = green r' k') (hn : r root = 1) (hn' : r' root = 1)
    (hd : ∀ i, delta r a k i i ≠ 0)
    (hdiag : ∀ i, delta r a k i i = delta r' a' k' i i)
    (hedge : ∀ i j, G.Adj i j → delta r a k i j = delta r' a' k' i j) :
    r' = r ∧ ∀ i j, i ≠ j → k' i j = k i j := by
  let Q := returnTime (PrincipalInverse.killedMatrix r k)
  let Q' := returnTime (PrincipalInverse.killedMatrix r' k')
  let γ := fun i => (normalizer (PrincipalInverse.killedMatrix r k) a)⁻¹ * ((1-green r k)*ᵥa) i
  let γ' := fun i => (normalizer (PrincipalInverse.killedMatrix r' k') a')⁻¹ * ((1-green r'
    k')*ᵥa') i
  have he : ∀ i j, delta r a k i j = γ i * Q j := actual_delta_entry r a k hr hk ha
  have he' : ∀ i j, delta r' a' k' i j = γ' i * Q' j := actual_delta_entry r' a' k' hr' hk' ha'
  obtain ⟨c,_,hs⟩ := RankOneClocks.partial_rank_one_proportional G root hconn γ γ' Q Q'
    (PositiveResponse.returnTime_pos r k hr hk)
    (PositiveResponse.returnTime_pos r' k' hr' hk')
    (fun i => (he i i) ▸ hd i)
    (fun i => (he i i).symm.trans ((hdiag i).trans (he' i i)))
    (fun i j hij => (he i j).symm.trans ((hedge i j hij).trans (he' i j)))
  exact normalized_hidden_dynamics_unique r r' k k' hr hr' hk hk' hG root hn hn' c hs

end
end CXS6106n.PhysicalClocks
