/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapEntropyTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockEntropyRatios
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EntropyIncrements

/-!
# Zero entropy for capped-gap limit profiles

A positive capped-gap entropy rate would, after choosing one sufficiently long
input-window multiplier, force a uniform positive lower bound on the block
entropy ratios of an input-clock limit profile.  Complete determinism makes that
input profile have entropy rate zero, contradicting convergence of its block
entropy ratios.  This is the entropy-transfer conclusion in Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Restricting the block-entropy ratios to positive multiples preserves their
limit at the entropy rate.  This is the final subsequence step in the entropy
transfer argument for Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem entropyRate_multiples_tendsto
    {C : Type*} [Fintype C] (μ : BlockFamily C)
    {D : ℕ} (hD : 0 < D) :
    Tendsto
      (fun m : ℕ =>
        μ.blockEntropy (D * (m + 1)) /
          ((D * (m + 1) : ℕ) : ℝ))
      atTop (𝓝 μ.entropyRate) := by
  let multipleIndex : ℕ → ℕ := fun m => D * m + (D - 1)
  have hindexMono : StrictMono multipleIndex := by
    intro i j hij
    dsimp [multipleIndex]
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left hij hD) (D - 1)
  have hraw :
      Tendsto
        (fun m : ℕ =>
          μ.blockEntropy (multipleIndex m + 1) /
            ((multipleIndex m + 1 : ℕ) : ℝ))
        atTop (𝓝 μ.entropyRate) :=
    (entropyRate_tendsto μ).comp hindexMono.tendsto_atTop
  have hDone : 1 ≤ D := by omega
  have hindexValue (m : ℕ) :
      multipleIndex m + 1 = D * (m + 1) := by
    dsimp [multipleIndex]
    rw [Nat.add_assoc, Nat.sub_add_cancel hDone,
      Nat.mul_add, Nat.mul_one]
  simpa only [hindexValue] using hraw

/-- Every stationary capped-gap profile selected from a completely deterministic
range indicator has zero entropy rate.  This is the zero-entropy conclusion in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem cappedGap_limit_entropy_zero
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    {L : ℕ} (hL : 0 < L)
    {S : Set ℕ} {lamProfile : BlockFamily (Fin (L + 1))}
    (hlamProfile : IsLimitProfile (cappedGap τ L) S lamProfile) :
    lamProfile.entropyRate = 0 := by
  rcases exists_transfer_subsequence τ hτ hgrowth hlamProfile with
    ⟨C, hC, hlinear, T, _hTsub, _hTinf, hlamT,
      μ, hμ, rho, hrhoLower, _hrhoUpper, hrho⟩
  have hdet : IsCompletelyDeterministic (rangeIndicator τ) := by
    exact hcd
  have hμzero : μ.entropyRate = 0 :=
    hdet (τ '' T) μ hμ
  refine le_antisymm ?_ (entropyRate_nonneg lamProfile)
  by_contra hnonpos
  have hratePos : 0 < lamProfile.entropyRate :=
    lt_of_not_ge hnonpos
  have hLoneNat : 1 ≤ L := by omega
  have hLoneReal : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hLoneNat
  have hlogNonneg : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg hLoneReal
  obtain ⟨D, hDlarge⟩ :=
    exists_nat_gt
      (2 * C * Real.log (L : ℝ) / lamProfile.entropyRate)
  have hthresholdNonneg :
      0 ≤ 2 * C * Real.log (L : ℝ) /
        lamProfile.entropyRate := by
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (by norm_num) (le_of_lt hC))
        hlogNonneg)
      (le_of_lt hratePos)
  have hDreal : 0 < (D : ℝ) :=
    lt_of_le_of_lt hthresholdNonneg hDlarge
  have hD : 0 < D := Nat.cast_pos.mp hDreal
  have hlarge :
      2 * C * Real.log (L : ℝ) <
        (D : ℝ) * lamProfile.entropyRate :=
    (div_lt_iff₀ hratePos).mp hDlarge
  have hcross :
      (C * Real.log (L : ℝ)) * 2 <
        lamProfile.entropyRate * (D : ℝ) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hlarge
  have hpenalty :
      C / (D : ℝ) * Real.log (L : ℝ) <
        lamProfile.entropyRate / 2 := by
    have hquotient :
        (C * Real.log (L : ℝ)) / (D : ℝ) <
          lamProfile.entropyRate / 2 :=
      (div_lt_div_iff₀ hDreal (by norm_num)).2 hcross
    calc
      C / (D : ℝ) * Real.log (L : ℝ) =
          (C * Real.log (L : ℝ)) / (D : ℝ) := by ring
      _ < lamProfile.entropyRate / 2 := hquotient
  have hrhoPos : 0 < rho :=
    lt_of_lt_of_le (one_div_pos.mpr hC) hrhoLower
  have htransfer :
      ∀ m d : ℕ, 0 < m → 0 < d →
        rho *
            (lamProfile.blockEntropy m -
              (C / (d : ℝ)) * (m : ℝ) *
                Real.log (L : ℝ)) ≤
          μ.blockEntropy (d * m) :=
    cappedGap_entropy_transfer
      τ hτ hC hlinear hL hlamT hμ hrho
  let delta : ℝ :=
    rho * (lamProfile.entropyRate / 2) / (D : ℝ)
  have hdeltaPos : 0 < delta := by
    dsimp [delta]
    exact div_pos
      (mul_pos hrhoPos
        (div_pos hratePos (by norm_num)))
      hDreal
  have hratioLower (m : ℕ) (hm : 0 < m) :
      delta ≤
        μ.blockEntropy (D * m) / ((D * m : ℕ) : ℝ) := by
    have hmReal : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrateRatio := entropyRate_le_blockRatio lamProfile hm
    have hblock :
        (m : ℝ) * lamProfile.entropyRate ≤
          lamProfile.blockEntropy m := by
      have hmul := (le_div_iff₀ hmReal).mp hrateRatio
      simpa [mul_comm] using hmul
    let penalty : ℝ :=
      C / (D : ℝ) * Real.log (L : ℝ)
    have hpenaltyBound :
        penalty ≤ lamProfile.entropyRate / 2 := by
      simpa [penalty] using hpenalty.le
    have hinterior :
        (m : ℝ) * (lamProfile.entropyRate / 2) ≤
          lamProfile.blockEntropy m -
            (C / (D : ℝ)) * (m : ℝ) *
              Real.log (L : ℝ) := by
      calc
        (m : ℝ) * (lamProfile.entropyRate / 2) ≤
            (m : ℝ) * (lamProfile.entropyRate - penalty) := by
          apply mul_le_mul_of_nonneg_left
          · linarith
          · exact Nat.cast_nonneg m
        _ = (m : ℝ) * lamProfile.entropyRate -
              penalty * (m : ℝ) := by ring
        _ ≤ lamProfile.blockEntropy m -
              penalty * (m : ℝ) :=
          sub_le_sub_right hblock _
        _ = lamProfile.blockEntropy m -
              (C / (D : ℝ)) * (m : ℝ) *
                Real.log (L : ℝ) := by
          dsimp [penalty]
          ring
    have hscaled :
        rho * ((m : ℝ) * (lamProfile.entropyRate / 2)) ≤
          μ.blockEntropy (D * m) := by
      calc
        rho * ((m : ℝ) * (lamProfile.entropyRate / 2)) ≤
            rho *
              (lamProfile.blockEntropy m -
                (C / (D : ℝ)) * (m : ℝ) *
                  Real.log (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hinterior (le_of_lt hrhoPos)
        _ ≤ μ.blockEntropy (D * m) :=
          htransfer m D hm hD
    have hDm : 0 < D * m := Nat.mul_pos hD hm
    have hDmReal : 0 < ((D * m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hDm
    apply (le_div_iff₀ hDmReal).2
    have hdeltaMul :
        delta * ((D * m : ℕ) : ℝ) =
          rho * ((m : ℝ) * (lamProfile.entropyRate / 2)) := by
      dsimp [delta]
      rw [Nat.cast_mul]
      field_simp [ne_of_gt hDreal]
    rw [hdeltaMul]
    exact hscaled
  have hsubsequence :
      Tendsto
        (fun m : ℕ =>
          μ.blockEntropy (D * (m + 1)) /
            ((D * (m + 1) : ℕ) : ℝ))
        atTop (𝓝 0) := by
    simpa [hμzero] using
      (entropyRate_multiples_tendsto μ hD)
  have hconstant :
      Tendsto (fun _ : ℕ => delta) atTop (𝓝 delta) :=
    tendsto_const_nhds
  have hdeltaLeZero : delta ≤ 0 :=
    le_of_tendsto_of_tendsto'
      hconstant hsubsequence
      (fun m => hratioLower (m + 1) (Nat.succ_pos m))
  exact (not_le_of_gt hdeltaPos) hdeltaLeZero

end

end Agafonov.Kamae1973
