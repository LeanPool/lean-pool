/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.BoundJ.Boundary
import LeanPool.FPPFluctuations.BoundJ.Erase
import LeanPool.FPPFluctuations.BoundJ.Kernel
import LeanPool.FPPFluctuations.BoundJ.Measurable
import LeanPool.FPPFluctuations.BoundJ.Window
import LeanPool.FPPFluctuations.BoundJ.Rec.Counting
import LeanPool.FPPFluctuations.BoundJ.Rec.Scales
import LeanPool.FPPFluctuations.Usable.Select

/-! The contact-mass recurrence of Section 7. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open Strip Gate Record Shift Exp Slab

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- **BOUNDJ-R** (eq. `rec`, l.741–782), conditional on the good-interior step (`hgood`, the exact
conclusion of `goodint_of_usable`). Fix `c_I` from `Usable.exists_isSelected_of_growth`, then
`A = max A₀ 1`, `R₀ = h^5000`. Split `J(h)` (`contactMassOn_le_add`) into boundary
(`contactMassOn_boundary_le`), interior off `𝒳_p` (`measure_le_sum_of_sigmaKernel`,
`nullMeasurableSet_isEndWindow`, `ncard_endWindow_le`, `lintegral_tsum_measure_le_of_count`,
`card_gateCands_le`; a polynomial bound for the reciprocal threshold) and interior on `𝒳_p`
(`measure_inter_le_of_erase` with `isContact_of_agree_off_ball`, `C₈ h^5000 ≤ h^6000`). -/
theorem contactMass_rec_of_goodint_of_growth (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hS : CondS X M)
    (hgood : ∃ p₁ : ℝ, 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ K P : ℝ, 0 ≤ K ∧ 0 ≤ P ∧
      ∀ c_I : ℝ, 0 < c_I → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
      ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
        ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
          X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
          ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∀ c : ℝ, (frameOf X hm hX n a b hn hab ω).IsContact h c p →
            ∃ s ∈ I, ∃ θσ ∈ gateCands (unitsK A h * s),
              ENNReal.ofReal (p₁ ^ unitsK A h / 2) ≤
                Infra.Resampling.sigmaKernel (X.info (gateRect (label p) θσ.1 θσ.2 K P
                  (unitsK A h * s) (unitsK A h * envelope X s))ᶜ) X.P ω
                  {ω' | IsEndWindow (frameOf X hm hX n a b hn hab ω')
                    (ϑ * (unitsK A h * envelope X s)) c ((P + 2) * (unitsK A h * s)) p})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ C₇ c₇ h₂ : ℝ, 0 < c₇ ∧ ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ), h₂ ≤ h →
      contactMass X hm hX n a b hn hab h ≤
        ENNReal.ofReal (h ^ C₇) + ENNReal.ofReal (Real.exp (-(c₇ * Real.log h ^ 2))) *
          contactMass X hm hX n a b hn hab (h ^ (6000 : ℝ)) := by
  classical
  obtain ⟨cI, hSelect, hcI, hselect⟩ :=
    Usable.exists_isSelected_of_growth m M X hnorm hm hX hS hgrowth
  obtain ⟨p₁, hp₁, hp₁le, θ, hθ, K, P, _hK, hP, hgood⟩ := hgood
  obtain ⟨c₀, hc₀, A₀, hgood⟩ := hgood cI hcI
  let A := max A₀ 1
  have hA : 1 ≤ A := le_max_right _ _
  obtain ⟨hGood, hgood⟩ := hgood A (le_max_left _ _)
  let ε := min 1 θ
  have hε : 0 < ε := lt_min one_pos hθ
  obtain ⟨hSmall, hsmall⟩ := Usable.selected_small_of_condS m M X hnorm hm hX hS ε hε A hA
  obtain ⟨CB, hB, hboundary⟩ := contactMassOn_boundary_le m M X hnorm hm hX
  obtain ⟨C, hC, hwindow⟩ := ncard_endWindow_le m M
  obtain ⟨C₈, hC₈, herase⟩ := isContact_of_agree_off_ball m M
  let d := A * Real.log (1 / p₁) + 50001
  let hBase := max hSelect (max hGood (max hSmall hB))
  let hCoeff := max 2 (max (A + 1) (max θ (max (P + 2)
    (max (4 * Real.pi + 4) (max (9 * C) (max (2 * (1 + 2 * M)) (max (2 / p₁) C₈)))))))
  refine ⟨max CB d + 1, c₀, max hBase hCoeff, hc₀, ?_⟩
  intro n a b hn hab h hh
  have hhBase := (le_max_left hBase hCoeff).trans hh
  have hhCoeff := (le_max_right hBase hCoeff).trans hh
  simp only [hBase, max_le_iff] at hhBase
  simp only [hCoeff, max_le_iff] at hhCoeff
  obtain ⟨hhSelect, hhGood, hhSmall, hhB⟩ := hhBase
  obtain ⟨hh2, hhA, hhθ, hhP, hhπ, hhC, hhM, hhp, hh8⟩ := hhCoeff
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  obtain ⟨I, hI, hIlarge⟩ := hselect h hhSelect
  let k := unitsK A h
  let ℓ (s : ℝ) := (k : ℝ) * s
  let H (s : ℝ) := (k : ℝ) * envelope X s
  let T := h ^ (5000 : ℝ)
  let q := ENNReal.ofReal (p₁ ^ k / 2)
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have liftH (r : ℝ) (hr : 1 ≤ r) : h ≤ h ^ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 hr
  have hhT : h ≤ T := liftH 5000 (by norm_num)
  have hT : 1 ≤ T := hh1.trans hhT
  have hlarge : C₈ * T ≤ h ^ (6000 : ℝ) := by
    calc
      _ ≤ h ^ (1000 : ℝ) * T :=
        mul_le_mul_of_nonneg_right (hh8.trans (liftH 1000 (by norm_num))) (by positivity)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hh1)]; norm_num
  have hIsmall : (I.card : ℝ) ≤ T := by
    calc
      _ ≤ 2 * h ^ (4000 : ℝ) := rec_card_selected_le hh2 hI
      _ ≤ h * h ^ (4000 : ℝ) := mul_le_mul_of_nonneg_right hh2 (by positivity)
      _ = h ^ ((1 : ℝ) + 4000) := by rw [Real.rpow_add (zero_lt_one.trans_le hh1), Real.rpow_one]
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have hℓ (s : ℝ) (hs : s ∈ I) : 0 ≤ ℓ s ∧ ℓ s ≤ h ^ (4002 : ℝ) := by
    obtain ⟨_, hslo, hshi⟩ := hI.1 s hs
    have hs0 : 0 ≤ s := (Real.rpow_nonneg hh0 _).trans hslo
    have hk : (k : ℝ) ≤ h ^ 2 := rec_unitsK_le hA hh1 hhA
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hs0, ?_⟩
    calc
      ℓ s ≤ h ^ 2 * h ^ (4000 : ℝ) := mul_le_mul hk hshi hs0 (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hh1)]
        norm_num
  have hprodT {x y : ℝ} (hx : x ≤ h) (hy0 : 0 ≤ y) (hy : y ≤ h ^ (4002 : ℝ)) :
      x * y ≤ T := by
    calc
      _ ≤ h * h ^ (4002 : ℝ) := mul_le_mul hx hy hy0 hh0
      _ = h ^ ((1 : ℝ) + 4002) := by rw [Real.rpow_add (zero_lt_one.trans_le hh1), Real.rpow_one]
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have hrad (s : ℝ) (hs : s ∈ I) : 1 ≤ θ * H s ∧ θ * H s ≤ T := by
    obtain ⟨_, hslo, hshi⟩ := hI.1 s hs
    obtain ⟨_, hlo, hup, _⟩ := hsmall h hhSmall s hslo hshi
    change h ≤ ε * H s at hlo
    change H s ≤ ε * ℓ s at hup
    have hH0 : 0 ≤ H s := nonneg_of_mul_nonneg_right (hh0.trans hlo) hε
    refine ⟨hh1.trans (hlo.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hH0)), ?_⟩
    have hHℓ : H s ≤ ℓ s := hup.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 θ) (hℓ s hs).1)
    exact hprodT hhθ hH0 (hHℓ.trans (hℓ s hs).2)
  have hlen (s : ℝ) (hs : s ∈ I) : 0 ≤ (P + 2) * ℓ s ∧ (P + 2) * ℓ s ≤ T :=
    ⟨mul_nonneg (by positivity) (hℓ s hs).1, hprodT hhP (hℓ s hs).1 (hℓ s hs).2⟩
  have htest p (hp : IsInterior n h p) := hgood h hhGood I hI hIlarge n a b hn hab p hp
  choose 𝒳 h𝒳m h𝒳rare h𝒳test using htest
  let B (p : ℤ × ℤ) := {ω : X.Ω | ¬ IsInterior n h p}
  let S (p : ℤ × ℤ) := {ω : X.Ω | ∃ hp : IsInterior n h p, ω ∉ 𝒳 p hp}
  let U (p : ℤ × ℤ) := {ω : X.Ω | ∃ hp : IsInterior n h p, ω ∈ 𝒳 p hp}
  have hSm p : NullMeasurableSet (S p) X.P := by
    by_cases hp : IsInterior n h p
    · have heq : S p = (𝒳 p hp)ᶜ := by ext ω; simp [S, hp]
      rw [heq]
      exact ((X.info_le _) _ (h𝒳m p hp)).nullMeasurableSet.compl
    · have heq : S p = ∅ := by ext ω; simp [S, hp]
      rw [heq]
      exact MeasurableSet.empty.nullMeasurableSet
  have hUm p : NullMeasurableSet (U p) X.P := by
    by_cases hp : IsInterior n h p
    · have heq : U p = 𝒳 p hp := by ext ω; simp [U, hp]
      rw [heq]
      exact ((X.info_le _) _ (h𝒳m p hp)).nullMeasurableSet
    · have heq : U p = ∅ := by ext ω; simp [U, hp]
      rw [heq]
      exact MeasurableSet.empty.nullMeasurableSet
  have hcover p : (univ : Set X.Ω) ⊆ B p ∪ (S p ∪ U p) := by
    intro ω _
    by_cases hp : IsInterior n h p
    · by_cases hw : ω ∈ 𝒳 p hp
      · exact Or.inr (Or.inr ⟨hp, hw⟩)
      · exact Or.inr (Or.inl ⟨hp, hw⟩)
    · exact Or.inl hp
  have hBm p : NullMeasurableSet (B p) X.P :=
    (MeasurableSet.const _).nullMeasurableSet
  have hsplit₁ := contactMassOn_le_add m M X hm hX n a b hn hab h (fun _ => univ)
    B (fun p => S p ∪ U p) hBm (fun p => (hSm p).union (hUm p)) hcover
  have hsplit₂ := contactMassOn_le_add m M X hm hX n a b hn hab h (fun p => S p ∪ U p)
    S U hSm hUm (fun _ => Subset.rfl)
  have hgoodMass : contactMassOn X hm hX n a b hn hab h S ≤ ENNReal.ofReal (h ^ d) := by
    have hmass := rec_lintegral_good_le m M X hm hX n a b hn hab I ℓ H
      (fun s => θ * H s) (fun s => (P + 2) * ℓ s) K P h T C hT hC hIsmall
      (hhπ.trans hhT) (hhC.trans hhT) (hhM.trans hhT)
      (fun s hs => ⟨(hℓ s hs).1, (hℓ s hs).2.trans
        (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))⟩) hrad hlen hwindow S hSm hq
      (by
        intro c p
        by_cases hp : IsInterior n h p
        · filter_upwards [h𝒳test p hp] with ω hw hω
          obtain ⟨hp', hω'⟩ := hω.2
          exact hw hω' c hω.1
        · exact Filter.Eventually.of_forall fun _ hω => (hp hω.2.choose).elim)
    refine hmass.trans ((mul_le_mul' (rec_inv_threshold_le hp₁ hp₁le hA hh1) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (h * h ^ (A * Real.log (1 / p₁))) * T ^ 10 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhp (by positivity)) (by positivity)
      _ = h ^ d := by
        rw [show T ^ 10 = h ^ (50000 : ℝ) by
          change (h ^ (5000 : ℝ)) ^ (10 : ℕ) = _
          rw [← Real.rpow_mul_natCast hh0]
          norm_num]
        nth_rw 1 [← Real.rpow_one h]
        rw [← Real.rpow_add (zero_lt_one.trans_le hh1), ← Real.rpow_add (zero_lt_one.trans_le hh1)]
        congr 1
        dsimp [d]
        ring
  let τ := ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2)))
  have hrareMass : contactMassOn X hm hX n a b hn hab h U ≤
      τ * contactMass X hm hX n a b hn hab (h ^ (6000 : ℝ)) := by
    rw [contactMass_eq_contactMassOn m M X hm hX n a b hn hab (h ^ (6000 : ℝ)),
      contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab _ _ hUm,
      contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab _ _
        (fun _ => MeasurableSet.univ.nullMeasurableSet)]
    rw [← lintegral_const_mul' τ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro c
    simp only
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro p
    simp only [inter_univ]
    by_cases hp : IsInterior n h p
    · have heq : U p = 𝒳 p hp := by ext ω; simp [U, hp]
      rw [heq]
      refine (measure_inter_le_of_erase X (label p) (by positivity : 0 ≤ T) (h𝒳m p hp)
        (nullMeasurableSet_isContact m M X hm hX n a b hn hab h c p) ?_).trans
        (mul_le_mul' (h𝒳rare p hp) le_rfl)
      intro ω ω' hagree hw
      exact rec_isContact_mono hlarge
        (herase (frameOf X hm hX n a b hn hab ω) (frameOf X hm hX n a b hn hab ω')
          rfl rfl rfl h c T p hh1 hhT (hlarge.trans hp.1.le) hagree hw)
    · have heq : U p = ∅ := by ext ω; simp [U, hp]
      rw [heq, inter_empty, measure_empty]
      exact zero_le
  rw [contactMass_eq_contactMassOn m M X hm hX n a b hn hab h]
  refine (hsplit₁.trans (add_le_add_right hsplit₂ _)).trans ?_
  have hpoly : ENNReal.ofReal (h ^ CB) + ENNReal.ofReal (h ^ d) ≤
      ENNReal.ofReal (h ^ (max CB d + 1)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ h ^ (max CB d) + h ^ (max CB d) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le hh1 (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hh1 (le_max_right _ _))
      _ = h ^ (max CB d) * 2 := by ring
      _ ≤ h ^ (max CB d) * h := mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hh1), Real.rpow_one]
  rw [← add_assoc]
  exact add_le_add ((add_le_add (hboundary n a b hn hab h hhB) hgoodMass).trans hpoly) hrareMass

end FPPFluctuations.BoundJ
