/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No meeting at the natural scale

The separation estimate in `intrinsic.tex`, lines 295–325, follows by applying
the integrated saving and loss bounds with the same transfer density.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

/-- The lag band has physical length `6 * δ * q`. -/
private theorem int_nomeet_final_integral_const {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 ≤ δ) (B : ℝ) :
    (∫ _ in intNomeetLagWindow q δ, B) = 6 * δ * q * B := by
  have hlen : 3 * δ * q - (-3 * δ * q) = 6 * δ * q := by ring
  have hnonneg : 0 ≤ 6 * δ * q := by positivity
  rw [intNomeetLagWindow, integral_const, measureReal_def, Measure.restrict_apply_univ,
    Real.volume_Icc, hlen, ENNReal.toReal_ofReal hnonneg, smul_eq_mul]

/-- Charge the domain error by its uniform bound on the lag band. The
integrable upper bound uses the loss integrand and a constant correction. -/
private theorem int_nomeet_final_compare_integrals
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {q δ s B : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hs : 0 < s)
    (G : Set (ℝ × Config 1)) (hG : MeasurableSet G)
    (ℓ : ℝ → ℝ≥0∞) (hℓ : Measurable ℓ) (hfinite : (∫⁻ c, ℓ c) < ⊤)
    (U V W : ℝ → ℝ)
    (hD : IntegrableOn (fun c => W c - V c) (intNomeetLagWindow q δ))
    (hdom : ∀ c ∈ intNomeetLagWindow q δ, |W c - U c| ≤ B)
    (hae : ∀ᵐ c ∂volume, V c - U c + s * (P {ω | (c, ω) ∈ G}).toReal ≤
      (ℓ c).toReal) :
    (∫ c in intNomeetLagWindow q δ, s * (P {ω | (c, ω) ∈ G}).toReal) ≤
      (∫ c in intNomeetLagWindow q δ, (ℓ c).toReal + (W c - V c)) + 6 * δ * q * B := by
  let L := intNomeetLagWindow q δ
  let S : ℝ → ℝ := fun c => s * (P {ω | (c, ω) ∈ G}).toReal
  have hL : MeasurableSet L := measurableSet_Icc
  have hS : Measurable S :=
    (measurable_measure_prodMk_left (ν := P) hG).ennreal_toReal.const_mul s
  have hiS : IntegrableOn S L := by
    have hc : IntegrableOn (fun _ : ℝ => s) L := continuous_const.integrableOn_Icc
    refine hc.mono' hS.aestronglyMeasurable (ae_of_all _ fun c => ?_)
    have hprob : (P {ω | (c, ω) ∈ G}).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := {ω | (c, ω) ∈ G}))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right hs.le hprob
  have hiℓ : Integrable (fun c => (ℓ c).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hℓ.aemeasurable hfinite.ne
  have hiLoss : IntegrableOn (fun c => (ℓ c).toReal + (W c - V c)) L :=
    hiℓ.integrableOn.add hD
  have hiB : IntegrableOn (fun _ : ℝ => B) L := continuous_const.integrableOn_Icc
  have hbound : ∀ᵐ c ∂volume.restrict L,
      S c ≤ ((ℓ c).toReal + (W c - V c)) + B := by
    filter_upwards [ae_restrict_of_ae (s := L) hae, ae_restrict_mem hL] with c hc hcL
    have hdom' := (abs_le.mp (hdom c hcL)).1
    change V c - U c + S c ≤ (ℓ c).toReal at hc
    linarith only [hc, hdom']
  calc
    (∫ c in L, S c) ≤ ∫ c in L, ((ℓ c).toReal + (W c - V c)) + B :=
      integral_mono_ae hiS (hiLoss.add hiB) hbound
    _ = _ := by
      rw [integral_add hiLoss hiB, int_nomeet_final_integral_const hq hδ]

/-- Use the linear bound on the scale to control both vanishing error terms
by a single inverse power of the reference length. -/
private theorem int_nomeet_final_tail_bound
    {x q δ C ξ : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (hξ : 0 ≤ ξ) (hupper : q ≤ C * x ^ (1 / 2 - ξ)) (m : ℕ) :
    6 * δ * q * m * (x ^ 4)⁻¹ + 6 * δ * q * (x ^ 2)⁻¹ ≤
      (6 * δ * C * (m + 1)) / x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hexponent : 1 / 2 - ξ ≤ (1 : ℝ) := by linarith only [hξ]
  have hpower : x ^ (1 / 2 - ξ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx hexponent).trans_eq (Real.rpow_one x)
  have hqlin := hupper.trans (mul_le_mul_of_nonneg_left hpower hC)
  have hinv : (x ^ 4)⁻¹ ≤ (x ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hxpos 2) (pow_le_pow_right₀ hx (by decide : 2 ≤ 4))
  calc
    6 * δ * q * m * (x ^ 4)⁻¹ + 6 * δ * q * (x ^ 2)⁻¹
        ≤ 6 * δ * q * m * (x ^ 2)⁻¹ + 6 * δ * q * (x ^ 2)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity)) le_rfl
    _ = (6 * δ * q * (m + 1)) * (x ^ 2)⁻¹ := by ring
    _ ≤ (6 * δ * (C * x) * (m + 1)) * (x ^ 2)⁻¹ := by
      gcongr
    _ = (6 * δ * C * (m + 1)) / x := by
      field_simp

/-- Assemble the natural-scale no-meeting estimate from the scale, ordered
offers, domain comparison, integrated loss, and integrated saving inputs. -/
theorem int_nomeet_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_nomeet_scale_bounds_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
            c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
            scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h_int_nomeet_ordered_offers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
          ∀ (h M : ℝ), 0 < h → 10 ≤ M →
          ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
          ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
            let N := intNomeetLength n h
            let p := intNomeetTilt μ n t γ
            let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
            2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            |p - deriv (slopeCost μ) t| ≤ η ∧
            (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
            PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F)
    (h_int_nomeet_domain_comparison_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (C ξ : ℝ) (_hC : 0 < C) (_hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
        (_hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
          scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
        (h M a b d e u v : ℝ) (_hh : 0 < h) (_hM : 10 ≤ M)
        (_hab : a ≤ b) (_hbd : b < d) (_hde : d ≤ e) (_huv : u ≤ v)
        (m k : ℕ),
        ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ), |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ 1 →
          let q := scaleR μ (n : ℕ) t
          let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
          let K' := intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)
          ∀ c ∈ intNomeetLagWindow q δ,
            |intNomeetMean P K' c - intNomeetMean P K c| ≤ (((n : ℕ) : ℝ) ^ k)⁻¹)
    (h_int_nomeet_integrated_loss :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ+) (t γ h ξ M δ : ℝ) (m : ℕ) (I J Y : Set ℝ)
        (_hN : 2 ≤ intNomeetLength n h) (_hM : 0 ≤ M) (_hδ : 0 ≤ δ)
        (_hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1))
        (ℓ : ℝ → ℝ≥0∞) (_hℓ : Measurable ℓ) (_hfinite : (∫⁻ c, ℓ c) < ⊤),
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
        let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
        let L := intNomeetLagWindow q δ
        let D := fun c => intNomeetMean P K' c - intNomeetShiftedMean P N m K c
        IntegrableOn D L ∧
          (∫ c in L, (ℓ c).toReal + D c) ≤ (∫⁻ c, ℓ c).toReal +
            12 * M * m * δ + 6 * δ * q * m * intNomeetPerturbation n)
    (h_int_nomeet_integrated_saving_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (ξ h M a b d e u v : ℝ) (_hξ : 0 < ξ) (_hh : 0 < h) (_hM : 10 ≤ M)
        (hab : a ≤ b) (_hbd : b < d) (hde : d ≤ e) (huv : u ≤ v),
        ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
          ∃ s : ℝ, 0 < s ∧ ∀ τ : ℝ, 0 < τ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
          ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
          ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
            let q := scaleR μ (n : ℕ) t
            let N := intNomeetLength n h
            let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
            let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
            let L := intNomeetLagWindow q δ
            ∃ (ℓ : ℝ → ℝ≥0∞) (G : Set (ℝ × Config 1)),
              Measurable ℓ ∧ (∫⁻ c, ℓ c) ≤ ENNReal.ofReal τ ∧
              MeasurableSet G ∧ G ⊆ intNomeetLagWitness K E ∧
              s * ((P E).toReal - ε) ≤ ∫ c in L, s * (P {ω | (c, ω) ∈ G}).toReal ∧
              (∀ᵐ c ∂volume,
                intNomeetShiftedMean P N m K c - intNomeetMean P K c +
                  s * (P {ω | (c, ω) ∈ G}).toReal ≤ (ℓ c).toReal))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      (∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ)) ∧
      ∀ (h M a b d e u v : ℝ), 0 < h → 10 ≤ M →
        ∀ (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v), b < d →
        ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ (t γ : ℕ+ → ℝ), (∀ n, |t n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
          Filter.limsup
            (fun n => P (intNomeetMeet μ n (t n) (γ n) h ξ M δ a b d e u v hab hde huv))
            atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨c, C, ξ, hc, hC, hξ, hξ', hscale⟩ :=
    h_int_nomeet_scale_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  have hupper n t ht := (hscale n t ht).2
  refine ⟨C, ξ, hC, hξ, hξ', hupper, ?_⟩
  intro h M a b d e u v hh hM hab hde huv hbd ε hε
  obtain ⟨δ₁, hδ₁, hδ₁le, hsave⟩ :=
    h_int_nomeet_integrated_saving_of_atom_lt_half F hexp hatom P hP μ hμ
      ξ h M a b d e u v hξ hh hM hab hbd hde huv
  obtain ⟨s, hs, hsave⟩ := hsave (ε / 4) (by positivity)
  let budget := s * (ε / 4)
  have hbudget : 0 < budget := mul_pos hs (by positivity)
  have htransfer : 0 < budget / 2 := div_pos hbudget (by norm_num)
  obtain ⟨m, hm, hsave⟩ := hsave (budget / 2) htransfer
  have hMpos : 0 < M := (by norm_num : (0 : ℝ) < 10).trans_le hM
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hcoeff : 0 < 12 * M * (m : ℝ) := by positivity
  let δ₀ := min δ₁ (budget / (12 * M * m))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (div_pos hbudget hcoeff)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδle t γ ht hγ
  have hδsmall : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
  have hδunit : δ ≤ 1 := hδsmall.trans hδ₁le
  have hstripCost : 12 * M * m * δ ≤ budget := by
    rw [mul_comm]
    exact (le_div_iff₀ hcoeff).mp (hδle.trans (min_le_right _ _))
  have hsaveN := hsave m le_rfl δ hδ hδsmall
  have hdomN := h_int_nomeet_domain_comparison_of_atom_lt_half F hexp hatom P hP μ hμ
    C ξ hC hξ hξ' hupper h M a b d e u v hh hM hab hbd hde huv m 2
  obtain ⟨κ, hκ, hoffers⟩ :=
    h_int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ
  have hofferN := hoffers 1 zero_lt_one h M hh hM
  have hcast : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have htailN : ∀ᶠ n : ℕ+ in atTop, (6 * δ * C * (m + 1)) / budget ≤ ((n : ℕ) : ℝ) :=
    hcast.eventually_ge_atTop _
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => bot_le) ?_
  filter_upwards [hsaveN, hdomN, hofferN, htailN] with n hnSave hnDom hnOffer hnTail
  let x : ℝ := (n : ℕ)
  let q := scaleR μ (n : ℕ) (t n)
  let N := intNomeetLength n h
  let K := intNomeetCompetition μ n (t n) (γ n) h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
  let K' := intNomeetCompetition μ n (t n) (γ n) h ξ M m (Icc a b) (Icc d e) (Icc u v)
  let E := intNomeetMeet μ n (t n) (γ n) h ξ M δ a b d e u v hab hde huv
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ ((n : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt n.pos)
  have hq : 0 ≤ q := (mul_nonneg hc.le (Real.rpow_nonneg (zero_le_one.trans hx) _)).trans
    (hscale n (t n) (ht n)).1
  obtain ⟨hN, htilt, _, _, _⟩ :=
    hnOffer (t n) (γ n) ξ (ht n) (hγ n) (Icc u v) a b d e hab hbd hde
  have hmargin : |intNomeetTilt μ n (t n) (γ n)| < μ.val (pt2 0 1) :=
    htilt.trans_lt (by linarith only [hκ])
  obtain ⟨ℓ, G, hℓ, hℓbudget, hG, _, hsaving, hae⟩ := hnSave (t n) (γ n) (ht n) (hγ n)
  have hfinite : (∫⁻ c, ℓ c) < ⊤ := hℓbudget.trans_lt ENNReal.ofReal_lt_top
  have hℓle : (∫⁻ c, ℓ c).toReal ≤ budget := by
    calc
      (∫⁻ c, ℓ c).toReal ≤ (ENNReal.ofReal (budget / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hℓbudget
      _ = budget / 2 := ENNReal.toReal_ofReal htransfer.le
      _ ≤ budget := by linarith only [hbudget]
  obtain ⟨hD, hloss⟩ := h_int_nomeet_integrated_loss F hexp hatom P hP μ hμ
    n (t n) (γ n) h ξ M δ m (Icc a b) (Icc d e) (Icc u v)
    hN hMpos.le hδ.le hmargin ℓ hℓ hfinite
  have hcompare := int_nomeet_final_compare_integrals P hq hδ.le hs G hG ℓ hℓ hfinite
    (intNomeetMean P K) (intNomeetShiftedMean P N m K) (intNomeetMean P K') hD
    (hnDom (t n) (γ n) δ (ht n) (hγ n) hδ hδunit) hae
  have hcombined :
      s * ((P E).toReal - ε / 4) ≤
        (∫⁻ c, ℓ c).toReal + 12 * M * m * δ +
          6 * δ * q * m * (x ^ 4)⁻¹ + 6 * δ * q * (x ^ 2)⁻¹ :=
    hsaving.trans (hcompare.trans (add_le_add hloss le_rfl))
  have htail : 6 * δ * q * m * (x ^ 4)⁻¹ + 6 * δ * q * (x ^ 2)⁻¹ ≤ budget := by
    refine (int_nomeet_final_tail_bound hx hq hδ.le hC.le hξ.le (hupper n (t n) (ht n)) m).trans ?_
    apply (div_le_iff₀ (zero_lt_one.trans_le hx)).mpr
    simpa only [mul_comm budget x] using (div_le_iff₀ hbudget).mp hnTail
  have hreal : (P E).toReal ≤ ε := by
    apply le_of_not_gt
    intro he
    have hstrict : s * (ε - ε / 4) < s * ((P E).toReal - ε / 4) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right he _) hs
    have htotal : s * ((P E).toReal - ε / 4) ≤ 3 * budget := by
      linarith only [hcombined, hℓle, hstripCost, htail]
    dsimp [budget] at htotal
    linarith only [hstrict, htotal]
  change P E ≤ ENNReal.ofReal ε
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hreal

end FPPLattice
