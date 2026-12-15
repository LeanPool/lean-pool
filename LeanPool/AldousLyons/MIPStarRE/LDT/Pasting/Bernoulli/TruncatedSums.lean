/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.Defs.Tuples

/-!
# Section 12 pasting: Bernoulli truncated sums

Truncated type sums and their one-step recurrence.
-/

@[expose] public section

namespace MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bernoulli recurrence weights -/

private lemma gHatTypeWeight_le {k : ℕ} (τ : GHatType k) :
    gHatTypeWeight τ ≤ k := by
  unfold gHatTypeWeight
  simpa using (Finset.card_filter_le
    (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k => τ i))

private lemma gHatTypeWeight_prepend_true {k : ℕ} (τ : GHatType k) :
    gHatTypeWeight (prependTypeBit true τ) = gHatTypeWeight τ + 1 := by
  unfold gHatTypeWeight
  rw [Fin.card_filter_univ_succ]
  simp [prependTypeBit, Fin.cons_zero, Fin.cons_succ, add_comm]

private lemma gHatTypeWeight_prepend_false {k : ℕ} (τ : GHatType k) :
    gHatTypeWeight (prependTypeBit false τ) = gHatTypeWeight τ := by
  unfold gHatTypeWeight
  rw [Fin.card_filter_univ_succ]
  simp [prependTypeBit, Fin.cons_zero, Fin.cons_succ]

private lemma gHatTypeOperator_nonneg
    (G : MIPStarRE.Quantum.Op ι)
    (hGpsd : 0 ≤ G)
    (hGleOne : G ≤ 1)
    {k : ℕ} (τ : GHatType k) :
    0 ≤ gHatTypeOperator G τ := by
  have hcomm : Commute G (1 - G) :=
    (Commute.one_right G).sub_right (Commute.refl G)
  have hGpow : 0 ≤ G ^ gHatTypeWeight τ := by
    exact (Matrix.PosSemidef.pow (Matrix.nonneg_iff_posSemidef.mp hGpsd) _).nonneg
  have hIGpow : 0 ≤ (1 - G) ^ (k - gHatTypeWeight τ) := by
    exact
      (Matrix.PosSemidef.pow
        (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hGleOne)) _).nonneg
  have hcommPow : Commute (G ^ gHatTypeWeight τ) ((1 - G) ^ (k - gHatTypeWeight τ)) :=
    (hcomm.pow_left _).pow_right _
  exact Commute.mul_nonneg hGpow hIGpow hcommPow

private lemma gHatTypeOperator_prepend_true
    (G : MIPStarRE.Quantum.Op ι)
    {k : ℕ} (τ : GHatType k) :
    gHatTypeOperator G (prependTypeBit true τ) = gHatTypeOperator G τ * G := by
  have hcomm : Commute G (1 - G) :=
    (Commute.one_right G).sub_right (Commute.refl G)
  have hsub : k + 1 - (gHatTypeWeight τ + 1) = k - gHatTypeWeight τ := by
    have hweight_le : gHatTypeWeight τ ≤ k := gHatTypeWeight_le τ
    omega
  unfold gHatTypeOperator
  rw [gHatTypeWeight_prepend_true, hsub, pow_succ]
  calc
    (G ^ gHatTypeWeight τ * G) * (1 - G) ^ (k - gHatTypeWeight τ)
      = G ^ gHatTypeWeight τ * (G * (1 - G) ^ (k - gHatTypeWeight τ)) := by
          simp [mul_assoc]
    _ = G ^ gHatTypeWeight τ * ((1 - G) ^ (k - gHatTypeWeight τ) * G) := by
          rw [(hcomm.pow_right _).eq]
    _ = (G ^ gHatTypeWeight τ * (1 - G) ^ (k - gHatTypeWeight τ)) * G := by
          simp [mul_assoc]

private lemma gHatTypeOperator_prepend_false
    (G : MIPStarRE.Quantum.Op ι)
    {k : ℕ} (τ : GHatType k) :
    gHatTypeOperator G (prependTypeBit false τ) = gHatTypeOperator G τ * (1 - G) := by
  have hsub : k + 1 - gHatTypeWeight τ = k - gHatTypeWeight τ + 1 := by
    have hweight_le : gHatTypeWeight τ ≤ k := gHatTypeWeight_le τ
    omega
  unfold gHatTypeOperator
  rw [gHatTypeWeight_prepend_false, hsub, pow_succ]
  simp [mul_assoc]

/-- Each Boolean-type monomial commutes with the base operator `G`. -/
lemma gHatTypeOperator_commute_base
    (G : MIPStarRE.Quantum.Op ι) {k : ℕ} (τ : GHatType k) :
    Commute (gHatTypeOperator G τ) G := by
  have hcomm : Commute G (1 - G) := (Commute.one_right G).sub_right (Commute.refl G)
  have hleft : Commute (G ^ gHatTypeWeight τ) G := (Commute.refl G).pow_left _
  have hright : Commute ((1 - G) ^ (k - gHatTypeWeight τ)) G := hcomm.symm.pow_left _
  unfold gHatTypeOperator
  exact hleft.mul_left hright

/-- Each Boolean-type monomial commutes with the complementary base operator `1 - G`. -/
lemma gHatTypeOperator_commute_one_sub_base
    (G : MIPStarRE.Quantum.Op ι) {k : ℕ} (τ : GHatType k) :
    Commute (gHatTypeOperator G τ) (1 - G) := by
  have hcomm : Commute G (1 - G) := (Commute.one_right G).sub_right (Commute.refl G)
  have hleft : Commute (G ^ gHatTypeWeight τ) (1 - G) := hcomm.pow_left _
  have hright : Commute ((1 - G) ^ (k - gHatTypeWeight τ)) (1 - G) :=
    (Commute.refl (1 - G)).pow_left _
  unfold gHatTypeOperator
  exact hleft.mul_left hright

/-- The truncated type sum commutes with the base operator `G`. -/
lemma truncatedTypeSums_commute_base
    (G : MIPStarRE.Quantum.Op ι) (d prefixLen : ℕ)
    {tailLen : ℕ} (τtail : GHatType tailLen) :
    Commute (truncatedTypeSums G d prefixLen τtail) G := by
  unfold truncatedTypeSums
  refine Commute.sum_left Finset.univ _ G ?_
  intro τprefix _
  by_cases h : d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight τtail
  · simpa [h] using gHatTypeOperator_commute_base G τprefix
  · simp [h]

/-- The truncated type sum commutes with the complementary base operator `1 - G`. -/
lemma truncatedTypeSums_commute_one_sub_base
    (G : MIPStarRE.Quantum.Op ι) (d prefixLen : ℕ)
    {tailLen : ℕ} (τtail : GHatType tailLen) :
    Commute (truncatedTypeSums G d prefixLen τtail) (1 - G) := by
  unfold truncatedTypeSums
  refine Commute.sum_left Finset.univ _ (1 - G) ?_
  intro τprefix _
  by_cases h : d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight τtail
  · simpa [h] using gHatTypeOperator_commute_one_sub_base G τprefix
  · simp [h]

/-- The full sum of type operators equals the identity.

This is the commuting binomial expansion
`∑ τ : GHatType k, G ^ |τ| * (1 - G) ^ (k - |τ|) = (G + (1 - G))^k = 1`. -/
private lemma full_gHatType_sum_eq_one
    (G : MIPStarRE.Quantum.Op ι) :
    ∀ prefixLen : ℕ, ∑ τprefix : GHatType prefixLen, gHatTypeOperator G τprefix = 1
  | 0 => by
      simp [gHatTypeOperator, gHatTypeWeight]
  | prefixLen + 1 => by
      have hsplit :
          (∑ τprefix : GHatType (prefixLen + 1),
              gHatTypeOperator G τprefix) =
            ∑ p : Bool × GHatType prefixLen,
              gHatTypeOperator G (Fin.cons p.1 p.2) := by
        exact (Fintype.sum_equiv
          ((Fin.consEquiv (fun _ : Fin (prefixLen + 1) => Bool)).symm)
          (fun τprefix => gHatTypeOperator G τprefix)
          (fun p => gHatTypeOperator G (Fin.cons p.1 p.2))
          (by
            intro τprefix
            simp))
      have hprod :
          (∑ p : Bool × GHatType prefixLen,
              gHatTypeOperator G (Fin.cons p.1 p.2)) =
            ∑ b : Bool,
              ∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G (Fin.cons b τprefix) := by
        simpa using
          (Fintype.sum_prod_type'
            (f := fun b τprefix => gHatTypeOperator G (Fin.cons b τprefix)))
      calc
        ∑ τprefix : GHatType (prefixLen + 1), gHatTypeOperator G τprefix
          = ∑ p : Bool × GHatType prefixLen,
              gHatTypeOperator G (Fin.cons p.1 p.2) := hsplit
        _ = ∑ b : Bool,
              ∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G (Fin.cons b τprefix) := hprod
        _ =
            (∑ τprefix : GHatType prefixLen,
              gHatTypeOperator G (Fin.cons true τprefix)) +
              ∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G (Fin.cons false τprefix) := by
                rw [Fintype.sum_bool]
        _ =
            (∑ τprefix : GHatType prefixLen,
              gHatTypeOperator G (prependTypeBit true τprefix)) +
              ∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G (prependTypeBit false τprefix) := by
                simp [prependTypeBit]
        _ =
            (∑ τprefix : GHatType prefixLen, gHatTypeOperator G τprefix * G) +
              ∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G τprefix * (1 - G) := by
                simp_rw [gHatTypeOperator_prepend_true, gHatTypeOperator_prepend_false]
        _ =
            (∑ τprefix : GHatType prefixLen, gHatTypeOperator G τprefix) * G +
              (∑ τprefix : GHatType prefixLen,
                gHatTypeOperator G τprefix) * (1 - G) := by
                rw [Finset.sum_mul, Finset.sum_mul]
        _ = 1 * G + 1 * (1 - G) := by
              simp [full_gHatType_sum_eq_one G prefixLen]
        _ = 1 := by
              have hcancel : G + (1 - G) = (1 : MIPStarRE.Quantum.Op ι) := by
                abel
              rw [one_mul, one_mul]
              exact hcancel

/-- `lem:truncated-type-sum-recurrence`.

This records the Hermitian, positivity, boundedness, and one-step recurrence
properties of the truncated type sums used in the `fromHToG` reduction. -/
theorem truncatedTypeSumRecurrence
    (G : MIPStarRE.Quantum.Op ι)
    (hGpsd : 0 ≤ G)
    (hGleOne : G ≤ 1)
    (d prefixLen : ℕ)
    {tailLen : ℕ} (τtail : GHatType tailLen) :
    (truncatedTypeSums G d prefixLen τtail)ᴴ = truncatedTypeSums G d prefixLen τtail ∧
      0 ≤ truncatedTypeSums G d prefixLen τtail ∧
      truncatedTypeSums G d prefixLen τtail ≤ 1 ∧
      truncatedTypeSums G d (prefixLen + 1) τtail =
        truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G +
          truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
  /-
  Paper reference: `references/ldt-paper/ld-pasting.tex`,
  `lem:truncated-type-sum-recurrence`.
  The proof is the commuting-polynomial argument in `G` and `I - G`.
  -/
  have hnonneg :
      0 ≤ truncatedTypeSums G d prefixLen τtail := by
    unfold truncatedTypeSums
    refine Finset.sum_nonneg ?_
    intro τprefix _
    split_ifs with hcond
    · exact gHatTypeOperator_nonneg G hGpsd hGleOne τprefix
    · simp
  have hle_one :
      truncatedTypeSums G d prefixLen τtail ≤ 1 := by
    calc
      truncatedTypeSums G d prefixLen τtail
        ≤ ∑ τprefix : GHatType prefixLen, gHatTypeOperator G τprefix := by
            unfold truncatedTypeSums
            refine Finset.sum_le_sum ?_
            intro τprefix _
            split_ifs with hcond
            · exact le_rfl
            · exact gHatTypeOperator_nonneg G hGpsd hGleOne τprefix
      _ = 1 := full_gHatType_sum_eq_one G prefixLen
  have hherm :
      (truncatedTypeSums G d prefixLen τtail)ᴴ = truncatedTypeSums G d prefixLen τtail := by
    exact (Matrix.nonneg_iff_posSemidef.mp hnonneg).isHermitian.eq
  have hsplit :
      truncatedTypeSums G d (prefixLen + 1) τtail =
        ∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι) := by
    unfold truncatedTypeSums
    exact (Fintype.sum_equiv
      ((Fin.consEquiv (fun _ : Fin (prefixLen + 1) => Bool)).symm)
      (fun τprefix =>
        if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight τtail then
          gHatTypeOperator G τprefix
        else (0 : MIPStarRE.Quantum.Op ι))
      (fun p =>
        if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
          gHatTypeOperator G (Fin.cons p.1 p.2)
        else (0 : MIPStarRE.Quantum.Op ι))
      (by
        intro τprefix
        simp))
  have hprod :
      (∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι)) =
        ∑ b : Bool,
          ∑ τprefix : GHatType prefixLen,
            if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons b τprefix)
            else (0 : MIPStarRE.Quantum.Op ι) := by
    simpa using
      (Fintype.sum_prod_type' (f := fun b τprefix =>
        if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
          gHatTypeOperator G (Fin.cons b τprefix)
        else (0 : MIPStarRE.Quantum.Op ι)))
  have htrue :
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons true τprefix)
          else (0 : MIPStarRE.Quantum.Op ι))) =
        truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G := by
    calc
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons true τprefix)
          else (0 : MIPStarRE.Quantum.Op ι)))
        =
          ∑ τprefix : GHatType prefixLen,
            ((if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight (prependTypeBit true τtail) then
              gHatTypeOperator G τprefix
            else (0 : MIPStarRE.Quantum.Op ι)) * G) := by
              refine Finset.sum_congr rfl ?_
              intro τprefix _
              have hcond :
                  (d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail) ↔
                    (d + 1 ≤ gHatTypeWeight τprefix +
                      gHatTypeWeight (prependTypeBit true τtail)) := by
                have hprefix :
                    gHatTypeWeight (Fin.cons true τprefix : GHatType (prefixLen + 1)) =
                      gHatTypeWeight τprefix + 1 := by
                  simpa [prependTypeBit] using gHatTypeWeight_prepend_true τprefix
                rw [hprefix, gHatTypeWeight_prepend_true]
                omega
              by_cases h : d + 1 ≤ gHatTypeWeight τprefix +
                  gHatTypeWeight (prependTypeBit true τtail)
              · have h' :
                    d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) +
                      gHatTypeWeight τtail :=
                  hcond.mpr h
                rw [ite_eq_left h', ite_eq_left h]
                simpa [prependTypeBit] using gHatTypeOperator_prepend_true G τprefix
              · have h' :
                    ¬ d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) +
                      gHatTypeWeight τtail := by
                  exact fun h' => h (hcond.mp h')
                simp [h, h']
      _ = truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G := by
            unfold truncatedTypeSums
            rw [Finset.sum_mul]
  have hfalse :
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons false τprefix)
          else (0 : MIPStarRE.Quantum.Op ι))) =
        truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
    calc
      (∑ τprefix : GHatType prefixLen,
          (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons false τprefix)
          else (0 : MIPStarRE.Quantum.Op ι)))
        =
          ∑ τprefix : GHatType prefixLen,
            ((if d + 1 ≤ gHatTypeWeight τprefix + gHatTypeWeight (prependTypeBit false τtail) then
              gHatTypeOperator G τprefix
            else (0 : MIPStarRE.Quantum.Op ι)) * (1 - G)) := by
              refine Finset.sum_congr rfl ?_
              intro τprefix _
              have hcond :
                  (d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail) ↔
                    (d + 1 ≤ gHatTypeWeight τprefix +
                      gHatTypeWeight (prependTypeBit false τtail)) := by
                have hprefix :
                    gHatTypeWeight (Fin.cons false τprefix : GHatType (prefixLen + 1)) =
                      gHatTypeWeight τprefix := by
                  simpa [prependTypeBit] using gHatTypeWeight_prepend_false τprefix
                simp [hprefix, gHatTypeWeight_prepend_false]
              by_cases h : d + 1 ≤ gHatTypeWeight τprefix +
                  gHatTypeWeight (prependTypeBit false τtail)
              · have h' :
                    d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) +
                      gHatTypeWeight τtail :=
                  hcond.mpr h
                rw [ite_eq_left h', ite_eq_left h]
                simpa [prependTypeBit] using gHatTypeOperator_prepend_false G τprefix
              · have h' :
                    ¬ d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) +
                      gHatTypeWeight τtail := by
                  exact fun h' => h (hcond.mp h')
                simp [h, h']
      _ = truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
            unfold truncatedTypeSums
            rw [Finset.sum_mul]
  refine ⟨hherm, hnonneg, hle_one, ?_⟩
  calc
    truncatedTypeSums G d (prefixLen + 1) τtail
      = ∑ p : Bool × GHatType prefixLen,
          if d + 1 ≤ gHatTypeWeight (Fin.cons p.1 p.2) + gHatTypeWeight τtail then
            gHatTypeOperator G (Fin.cons p.1 p.2)
          else (0 : MIPStarRE.Quantum.Op ι) := hsplit
    _ = ∑ b : Bool,
          ∑ τprefix : GHatType prefixLen,
            if d + 1 ≤ gHatTypeWeight (Fin.cons b τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons b τprefix)
            else (0 : MIPStarRE.Quantum.Op ι) := hprod
    _ = (∑ τprefix : GHatType prefixLen,
            (if d + 1 ≤ gHatTypeWeight (Fin.cons true τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons true τprefix)
            else (0 : MIPStarRE.Quantum.Op ι))) +
          (∑ τprefix : GHatType prefixLen,
            (if d + 1 ≤ gHatTypeWeight (Fin.cons false τprefix) + gHatTypeWeight τtail then
              gHatTypeOperator G (Fin.cons false τprefix)
            else (0 : MIPStarRE.Quantum.Op ι))) := by
              rw [Fintype.sum_bool]
    _ = truncatedTypeSums G d prefixLen (prependTypeBit true τtail) * G +
          truncatedTypeSums G d prefixLen (prependTypeBit false τtail) * (1 - G) := by
            rw [htrue, hfalse]

end MIPStarRE.LDT.Pasting
