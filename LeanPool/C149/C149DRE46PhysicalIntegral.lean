/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46SameWitnessCert
public import LeanPool.C149.C149.DRE43RateSupport

/-!
Spectral-layer integration for the same fixed-control generators and comparison matrices.
-/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE46SameWitness
open C003B.BlockGap C149.DRE43ThresholdSupport C149.DRE43Completion
open C149.TwoEigenvalueGeometricWrapper C149.DRE46Scalar

/-- Fixed-control physical spectral-layer support for the SAME compatible
rate generators and comparison matrices. The actual threshold frames are
arbitrary partial complex frames and the PSD comparison matrices need not
commute with either generator or the helper. The proof integrates the accepted
one-packet certificate on the full early interval and uses the actual empty
right cut and nested left mass on the full late interval. No desired-support
premise, profile statement, rank maximization or minimax exchange is used. -/
theorem repeatedHelper_physical_rate_support
    (N : ℕ) (hN : 0 < N)
    (E₀ E₁ : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ)
    (gamma₀ gamma₁ : (Fin N ⊕ Fin N) → ℝ)
    (hgamma₀ : ∀ i, 0 ≤ gamma₀ i) (hgamma₁ : ∀ i, 0 ≤ gamma₁ i)
    (hcap₀ : ∀ i, gamma₀ i ≤ 2) (hcap₁ : ∀ i, gamma₁ i ≤ 1)
    (hcompat : rateMatrix E₀ gamma₀ * repeatedHelper N (4 / 5) (1 / 5) *
      rateMatrix E₁ gamma₁ = 0)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hCsum : C₀ + C₁ = repeatedHelper N (4 / 5) (1 / 5)) :
    ∀ lam : ℝ, lam < (3/4:ℝ) →
      physicalRateOutput C₀ C₁ (1/2) 2 E₀ E₁ gamma₀ gamma₁ -
        lam*rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) ≤ Phi lam := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hTau := repeatedHelper_posDef N hN (4/5) (1/5)
    (by norm_num) (by norm_num)
  obtain ⟨hfloor,hceil⟩ := repeatedHelper_bounds N hN (4/5) (1/5) (by norm_num)
  have hhi : repeatedHelper N (4/5) (1/5) ≤
      (4*((1/5:ℝ)/(N:ℝ))) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
    have heq : 4*((1/5:ℝ)/(N:ℝ))=(4/5:ℝ)/(N:ℝ) := by ring
    rw [heq]
    exact hceil
  have htrace : rTr (repeatedHelper N (4/5) (1/5))=1 := by
    unfold rTr
    have htc : Matrix.trace (repeatedHelper N (4/5) (1/5))=1 := by
      simp only [repeatedHelper,Matrix.trace_diagonal,Fintype.sum_sum_type,
        Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      push_cast
      have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp
      norm_num
    rw [htc]
    norm_num
  let g : ℝ → ℝ := fun t => comparisonMass C₀ C₁ (1/2)
    (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
  let k : ℝ → ℝ := fun t => mass C₀ (cutFrame E₀ (rateCut gamma₀ t))
  let l : ℝ → ℝ := fun t => mass C₁ (cutFrame E₁ (rateCut gamma₁ t))
  have hg : ∀ u v, IntervalIntegrable g volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁
      (fun S => comparisonMass C₀ C₁ (1/2) (cutFrame E₀ S.1) (cutFrame E₁ S.2)) u v
  have hk : ∀ u v, IntervalIntegrable k volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₀ (cutFrame E₀ S.1)) u v
  have hl : ∀ u v, IntervalIntegrable l volume u v := fun u v =>
    finite_cut_integrable gamma₀ gamma₁ (fun S => mass C₁ (cutFrame E₁ S.2)) u v
  intro lam hlam
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      1*(g t-lam*(k t+l t))+(2-1)*((3/4:ℝ)-lam)*k t ≤ Phi lam := by
    have hcross := rate_cross_zero E₀ E₁ gamma₀ gamma₁
      (repeatedHelper N (4/5) (1/5)) hcompat t t ht.1.le ht.1.le
    have hb := actual_same_witness_pointwise
      (repeatedHelper N (4/5) (1/5)) C₀ C₁
      (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      ((1/5:ℝ)/(N:ℝ)) hTau.isHermitian htrace (div_pos (by norm_num) hNpos)
      hfloor hhi (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
      hcross hC₀ hC₁ hCsum lam hlam
    simpa only [show (2-1:ℝ)=1 by norm_num,one_mul] using hb
  have hlate (t : ℝ) (ht : t ∈ Ioo (1:ℝ) 2) :
      l t=0 ∧ g t=(3/4:ℝ)*k t := by
    have hempty := rateCut_eq_empty gamma₁ 1 t hcap₁ ht.1.le
    have hi : IsEmpty ↥(rateCut gamma₁ t) := by rw [hempty]; infer_instance
    let := hi
    constructor
    · dsimp only [l]
      rw [cutFrame_mass,hempty]
      simp
    · have hh := comparisonMass_empty_right C₀ C₁ (1/2) (by norm_num) (by norm_num)
        (cutFrame E₀ (rateCut gamma₀ t)) (cutFrame E₁ (rateCut gamma₁ t))
      norm_num only [show 1-(1/2:ℝ)^2=3/4 by norm_num] at hh
      exact hh
  have hnest : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (1:ℝ) 2, k t ≤ k s := by
    intro s hs t ht
    exact rate_mass_antitone gamma₀ E₀ C₀ hC₀ (le_of_lt (hs.2.trans ht.1))
  have hsupport := nested_threshold_integral 1 2 (3/4) lam (Phi lam)
    (by norm_num) (by norm_num) (sub_nonneg.mpr hlam.le) g k l hg hk hl hpoint hlate hnest
  have hY : physicalRateOutput C₀ C₁ (1/2) 2 E₀ E₁ gamma₀ gamma₁ =
      ∫ t in 0..2, g t := by
    unfold physicalRateOutput
    apply intervalIntegral.integral_congr
    intro t _
    exact physical_mass_eq C₀ C₁ (1/2) (by norm_num) (by norm_num) _ _
      (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
  have hX : (∫ t in 0..2, k t+l t) =
      rTr (C₀*rateMatrix E₀ gamma₀+C₁*rateMatrix E₁ gamma₁) := by
    rw [intervalIntegral.integral_add (hk 0 2) (hl 0 2),rTr_add]
    rw [show (∫ t in 0..2,k t)=rTr (C₀*rateMatrix E₀ gamma₀) from
      rate_input_integral gamma₀ E₀ C₀ 2 hgamma₀ hcap₀]
    rw [show (∫ t in 0..2,l t)=rTr (C₁*rateMatrix E₁ gamma₁) from
      rate_input_integral gamma₁ E₁ C₁ 2 hgamma₁ (fun i => (hcap₁ i).trans (by norm_num))]
  rw [hY,←hX]
  exact hsupport

end C149.DRE46SameWitness
