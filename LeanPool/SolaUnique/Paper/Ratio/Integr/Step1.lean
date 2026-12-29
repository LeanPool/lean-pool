/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.PiN
public import LeanPool.SolaUnique.Paper.Ratio.CvLocal
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Ratio.Setup.BandEnergy
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Flux
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Integr: Step1 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem remainder_pow_bound {p q Λ H e z w : ℝ} (hp : 0 < p)
    (hq : 0 ≤ q) (hpq : (p - 1) * q = p) (hΛ : 0 ≤ Λ) (hH : 1 ≤ H)
    (he : 0 ≤ e) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hsmall : e ≤ 2 * Λ * z ^ (p - 1))
    (hlarge : H ^ (1 / (2 * p)) < z → e ≤ Λ + z ^ (p - 1) * w) :
    e ^ q ≤ ((2 * Λ) ^ q + 2 ^ q * (Λ ^ q + 1)) * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * z ^ p) := by
  let D := (2 * Λ) ^ q + 2 ^ q * (Λ ^ q + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hwz : 0 ≤ w ^ q * z ^ p := by positivity
  have hΛq : 0 ≤ Λ ^ q := Real.rpow_nonneg hΛ _
  have htwo : 0 ≤ (2 : ℝ) ^ q := by positivity
  rcases le_or_gt z (H ^ (1 / (2 * p))) with h | h
  · have hzp := Real.rpow_le_rpow hz h hp.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ H),
      show 1 / (2 * p) * p = 1 / 2 by field_simp [hp.ne']] at hzp
    calc
      e ^ q ≤ (2 * Λ * z ^ (p - 1)) ^ q := Real.rpow_le_rpow he hsmall hq
      _ = (2 * Λ) ^ q * z ^ p := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hz _), ← Real.rpow_mul hz, hpq]
      _ ≤ D * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * z ^ p) := by
        apply mul_le_mul
        · dsimp [D]
          linarith [mul_nonneg htwo (by linarith : 0 ≤ Λ ^ q + 1)]
        · linarith
        · exact Real.rpow_nonneg hz _
        · exact hD
  · let a := z ^ (p - 1) * w
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hmax : 0 ≤ max Λ a := hΛ.trans (le_max_left _ _)
    have hsum : Λ + a ≤ 2 * max Λ a := by
      linarith [le_max_left Λ a, le_max_right Λ a]
    have hmaxq : max Λ a ^ q ≤ Λ ^ q + a ^ q := by
      rcases le_total Λ a with hle | hle
      · rw [max_eq_right hle]
        linarith
      · rw [max_eq_left hle]
        linarith [Real.rpow_nonneg ha q]
    have haq : a ^ q = w ^ q * z ^ p := by
      dsimp [a]
      rw [Real.mul_rpow (Real.rpow_nonneg hz _) hw, ← Real.rpow_mul hz, hpq, mul_comm]
    calc
      e ^ q ≤ (2 * max Λ a) ^ q := Real.rpow_le_rpow he ((hlarge h).trans hsum) hq
      _ = 2 ^ q * max Λ a ^ q := Real.mul_rpow (by norm_num) hmax
      _ ≤ 2 ^ q * (Λ ^ q + a ^ q) := mul_le_mul_of_nonneg_left hmaxq htwo
      _ ≤ D * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * z ^ p) := by
        rw [haq]
        have hD' : 2 ^ q * (Λ ^ q + 1) ≤ D := by
          dsimp [D]
          linarith [Real.rpow_nonneg (show 0 ≤ 2 * Λ by positivity) q]
        calc
          _ ≤ (2 ^ q * (Λ ^ q + 1)) * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * z ^ p) := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ htwo
            nlinarith [Real.rpow_nonneg (show 0 ≤ H by linarith) (1 / 2), mul_nonneg hΛq hwz,
              mul_nonneg hΛq (Real.rpow_nonneg (show 0 ≤ H by linarith) (1 / 2))]
          _ ≤ _ := mul_le_mul_of_nonneg_right hD' (by positivity)

private theorem dyadic_geometric (a : ℝ) (ha : a < 0) :
    (∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (i + 1 : ℕ)) ^ a)) < ⊤ := by
  let r := ENNReal.ofReal ((2 : ℝ) ^ a)
  have hr : r < 1 := by
    change ENNReal.ofReal ((2 : ℝ) ^ a) < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)
  have eq (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ (i + 1 : ℕ)) ^ a) = r * r ^ i := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ENNReal.ofReal_pow,
      pow_succ']
    positivity
  simp_rw [eq, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (hr.trans (by simp)) (tsum_geometric_lt_top.mpr hr)

private theorem dyadic_rpow (p : ℝ) (i : ℕ) :
    ((2 : ℝ) ^ (i + 1)) ^ (1 / (2 * p)) = (2 : ℝ) ^ (((i : ℝ) + 1) / (2 * p)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem dyadic_remainder_sum {C : ℝ} (hC : 0 ≤ C) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑' i, ENNReal.ofReal (w i)) < ⊤) :
    (∑' i : ℕ, ENNReal.ofReal (C * (((2 : ℝ) ^ (i + 1)) ^ (-1 / 2 : ℝ) +
      ((2 : ℝ) ^ (i + 1)) ^ (-1 : ℝ) + w i))) < ⊤ := by
  have he (i : ℕ) : ENNReal.ofReal
      (C * (((2 : ℝ) ^ (i + 1)) ^ (-1 / 2 : ℝ) + ((2 : ℝ) ^ (i + 1)) ^ (-1 : ℝ) + w i)) =
      ENNReal.ofReal C * (ENNReal.ofReal (((2 : ℝ) ^ (i + 1)) ^ (-1 / 2 : ℝ)) +
        ENNReal.ofReal (((2 : ℝ) ^ (i + 1)) ^ (-1 : ℝ)) + ENNReal.ofReal (w i)) := by
    have := hw i
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [he, ENNReal.tsum_mul_left, tsum_add]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨dyadic_geometric _ (by norm_num), dyadic_geometric _ (by norm_num)⟩, hsum⟩)

/-- `lem:integr#step1`: the weighted remainder satisfies
`(eq:dyadic)` on each compact and belongs to `L¹(K)`. The recession modulus is fixed. -/
theorem lem_integr.step1 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ)
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    (hAE : fieldlem.RecessionData Q p hp hpn ν Λ hb.2.1 (hb.2.2.1.trans hb.2.2.2.1) b A E ω)
    (I : ℕ) (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (m : Radon.LocalSigned Q) (_hm : IsLocalFluxLimitMeasure Q mSeq m)
    (_hpolar : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) :
    let S := ratioS v₁ v₂ cStar
    let q := conjExponent n p hp hpn
    let remainder := fun x => (len (E x (ratioXi H₁ x)) ^ q + len (E x (ratioZeta H₂ x)) ^ q) / S x
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      (∃ C : ℝ, ∀ H : ℝ, 1 ≤ H →
        ∫⁻ x in K ∩ {x | H ≤ S x ∧ S x < 2 * H}, ENNReal.ofReal (remainder x) ≤
          ENNReal.ofReal (C * (H ^ (-1 / 2 : ℝ) + H ^ (-1 : ℝ) + ω (H ^ (1 / (2 * p))) ^ q))) ∧
      IntegrableOn remainder K := by
  dsimp only
  intro K hK hKQ
  let S := ratioS v₁ v₂ cStar
  let G := ratioGradSum H₁ H₂
  let q := conjExponent n p hp hpn
  let R := fun x => (len (E x (ratioXi H₁ x)) ^ q + len (E x (ratioZeta H₂ x)) ^ q) / S x
  let D := (2 * Λ) ^ q + 2 ^ q * (Λ ^ q + 1)
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ q := div_nonneg hp0.le (by linarith)
  have hpq : (p - 1) * q = p := by
    dsimp [q, conjExponent]
    exact mul_div_cancel₀ _ (by linarith)
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSQ : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hμ : volume.restrict K ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (hKQ.trans hSQ) le_rfl
  have hμ' : volume.restrict K ≤ volume.restrict (Q' : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hKQ le_rfl
  obtain ⟨hGrowth, _, hSeries⟩ := (fieldlem Q p hp hpn ν Λ b hb).2.2.2 A E ω hAE
  obtain ⟨_, _, hEc, _, _, _, hAnti, hω, hRate, _⟩ := hAE
  obtain ⟨hu, hv⟩ := hset.gradients (p - 1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (memLp_of_isCompact hu.1 hK (hKQ.trans hSQ)).aemeasurable
  have hV := (memLp_of_isCompact hv.1 hK (hKQ.trans hSQ)).aemeasurable
  have hS : AEMeasurable S (volume.restrict K) := hU.add hV
  have hξ := (memLp_of_isCompact hu.2.1 hK (hKQ.trans hSQ)).aestronglyMeasurable
  have hζ := (memLp_of_isCompact hv.2.1 hK (hKQ.trans hSQ)).aestronglyMeasurable
  have hE (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : AEStronglyMeasurable F (volume.restrict K)) :
      AEStronglyMeasurable (fun x => E x (F x)) (volume.restrict K) :=
    aestronglyMeasurable_comp_of_caratheodory (fun z => (hEc.1 z).mono_measure hμ)
      (ae_mono hμ hEc.2) hF
  have hR : AEMeasurable R (volume.restrict K) :=
    (((continuous_len.comp_aestronglyMeasurable (hE _ hξ)).aemeasurable.pow_const q).add
      ((continuous_len.comp_aestronglyMeasurable (hE _ hζ)).aemeasurable.pow_const q)).div hS
  have hG₀ (x) : 0 ≤ G x := add_nonneg (len_nonneg _) (len_nonneg _)
  have hG : AEMeasurable G (volume.restrict K) :=
    (continuous_len.comp_aestronglyMeasurable hξ).aemeasurable.add
      (continuous_len.comp_aestronglyMeasurable hζ).aemeasurable
  obtain ⟨C₀, hC₀⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset K hK hKQ
  let C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  let M := (volume K).toReal
  let C := 2 * D * (M + C₁)
  have hC : 0 ≤ C := by dsimp [C, M]; positivity
  let band (H : ℝ) := {x | H ≤ S x ∧ S x < 2 * H}
  have hband (H : ℝ) : NullMeasurableSet (band H) (volume.restrict K) :=
    (nullMeasurableSet_le aemeasurable_const hS).inter (nullMeasurableSet_lt hS aemeasurable_const)
  have hbound (H : ℝ) (hH : 1 ≤ H) :
      ∫⁻ x in K ∩ band H, ENNReal.ofReal (R x) ≤
        ENNReal.ofReal (C * (H ^ (-1 / 2 : ℝ) + H ^ (-1 : ℝ) + ω (H ^ (1 / (2 * p))) ^ q)) := by
    let B := K ∩ band H
    let w := ω (H ^ (1 / (2 * p)))
    have hH0 : 0 < H := zero_lt_one.trans_le hH
    have hthreshold : 1 ≤ H ^ (1 / (2 * p)) := Real.one_le_rpow hH (by positivity)
    have hw : 0 ≤ w := hω _ hthreshold
    have hμB : volume.restrict B ≤ volume.restrict K := Measure.restrict_mono inter_subset_left
        le_rfl
    have hB : ∀ᵐ x ∂volume.restrict B, x ∈ band H := by
      rw [show B = band H ∩ K from inter_comm _ _, ← Measure.restrict_restrict₀ (hband H)]
      exact ae_restrict_mem₀ (hband H)
    let a := 2 * D * (H ^ (-1 / 2 : ℝ) + H ^ (-1 : ℝ))
    let d := 2 * D * w ^ q / H
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hGP : AEMeasurable (fun x => ENNReal.ofReal (G x ^ p)) (volume.restrict B) :=
      ((hG.mono_measure hμB).pow_const p).ennreal_ofReal
    calc
      ∫⁻ x in B, ENNReal.ofReal (R x) ≤
          ∫⁻ x in B, ENNReal.ofReal a + ENNReal.ofReal d * ENNReal.ofReal (G x ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [hB, ae_mono (hμB.trans hμ) hGrowth, ae_mono (hμB.trans hμ) hRate]
          with x hx hg hr
        have hpoint (z : Fin n → ℝ) (hzG : len z ≤ G x) :
            len (E x z) ^ q ≤ D * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * G x ^ p) := by
          refine (remainder_pow_bound hp0 hq hpq hΛ hH (len_nonneg _) (len_nonneg _) hw
              (hg.2.2 z).2 ?_).trans ?_
          · intro hz
            refine (hr z (hthreshold.trans hz.le)).trans ?_
            have hwz : ω (len z) ≤ w := hAnti hthreshold (hthreshold.trans hz.le) hz.le
            exact add_le_add_right (mul_le_mul_of_nonneg_left hwz
              (Real.rpow_nonneg (len_nonneg _) _)) _
          · gcongr
            exact len_nonneg _
        have hξG : len (ratioXi H₁ x) ≤ G x := le_add_of_nonneg_right (len_nonneg _)
        have hζG : len (ratioZeta H₂ x) ≤ G x := le_add_of_nonneg_left (len_nonneg _)
        have hnum := add_le_add (hpoint (ratioXi H₁ x) hξG) (hpoint (ratioZeta H₂ x) hζG)
        have hdiv : H ^ (1 / 2 : ℝ) / H = H ^ (-1 / 2 : ℝ) := by
          calc
            _ = H ^ (1 / 2 : ℝ) / H ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_sub hH0]; norm_num
        rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add ha
          (mul_nonneg hd (Real.rpow_nonneg (hG₀ x) _))]
        apply ENNReal.ofReal_le_ofReal
        calc
          R x ≤ (len (E x (ratioXi H₁ x)) ^ q + len (E x (ratioZeta H₂ x)) ^ q) / H :=
            div_le_div_of_nonneg_left
              (add_nonneg (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg (len_nonneg _)
                  _)) hH0 hx.1
          _ ≤ (D * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * G x ^ p) +
              D * (H ^ (1 / 2 : ℝ) + 1 + w ^ q * G x ^ p)) / H :=
            div_le_div_of_nonneg_right hnum hH0.le
          _ = a + d * G x ^ p := by
            dsimp [a, d]
            rw [Real.rpow_neg_one, ← hdiv]
            ring
      _ = ENNReal.ofReal a * volume B +
          ENNReal.ofReal d * ∫⁻ x in B, ENNReal.ofReal (G x ^ p) := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul'' _ hGP]
        simp only [Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal a * volume K + ENNReal.ofReal d * ENNReal.ofReal (C₁ * H) := by
        have hv : volume B ≤ volume K := measure_mono inter_subset_left
        have hg : (∫⁻ x in B, ENNReal.ofReal (G x ^ p)) ≤ ENNReal.ofReal (C₁ * H) := by
          refine (lintegral_mono_set (show B ⊆ K ∩ {x | S x < 2 * H} from
            fun _ hx => ⟨hx.1, hx.2.2⟩)).trans ?_
          exact (hC₀ H hH).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le))
        exact add_le_add (by gcongr) (by gcongr)
      _ = ENNReal.ofReal (a * M + d * (C₁ * H)) := by
        rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_mul ha,
          ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have he : a * M + d * (C₁ * H) =
            2 * D * (M * (H ^ (-1 / 2 : ℝ) + H ^ (-1 : ℝ)) + C₁ * w ^ q) := by
          dsimp [a, d]
          field_simp
        rw [he]
        change _ ≤ C * (H ^ (-1 / 2 : ℝ) + H ^ (-1 : ℝ) + w ^ q)
        unfold C
        rw [mul_assoc (2 * D)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hC₁ (add_nonneg (Real.rpow_nonneg hH0.le (-1 / 2))
          (Real.rpow_nonneg hH0.le (-1))), mul_nonneg (show 0 ≤ M from ENNReal.toReal_nonneg)
              (Real.rpow_nonneg hw q)]
  refine ⟨⟨C, hbound⟩, ?_⟩
  let H : ℕ → ℝ := fun i => (2 : ℝ) ^ (i + 1)
  have hH (i : ℕ) : 1 ≤ H i := one_le_pow₀ (by norm_num)
  have hcover : ∀ᵐ x ∂volume.restrict K, x ∈ ⋃ i, band (H i) := by
    filter_upwards [ae_mono hμ' hset.ae_bounds] with x hx
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show 1 ≤ S x by linarith [hx.2.2.1]) (by
        norm_num : (1 : ℝ) < 2)
    cases j with
    | zero => norm_num at hj'; linarith [hx.2.2.1]
    | succ i =>
      exact mem_iUnion.mpr ⟨i, hj, by simpa only [H, pow_succ'] using hj'⟩
  have hωpow (i : ℕ) : H i ^ (1 / (2 * p)) = (2 : ℝ) ^ (((i : ℝ) + 1) / (2 * p)) := dyadic_rpow p i
  have hωsum : (∑' i : ℕ, ENNReal.ofReal (ω (H i ^ (1 / (2 * p))) ^ q)) < ⊤ := by
    simp_rw [hωpow]
    exact hSeries.1.trans_lt hSeries.2
  have hsum : (∑' i : ℕ, ENNReal.ofReal
      (C * (H i ^ (-1 / 2 : ℝ) + H i ^ (-1 : ℝ) + ω (H i ^ (1 / (2 * p))) ^ q))) < ⊤ :=
    dyadic_remainder_sum hC
      (fun i => Real.rpow_nonneg (hω _ (Real.one_le_rpow (hH i) (by positivity))) q) hωsum
  have hpos : ∀ᵐ x ∂volume.restrict K, 0 ≤ R x := by
    filter_upwards [ae_mono hμ' hset.ae_bounds] with x hx
    exact div_nonneg
      (add_nonneg (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg (len_nonneg _) _))
      (by linarith [hx.2.2.1])
  apply (lintegral_ofReal_ne_top_iff_integrable hR.aestronglyMeasurable hpos).1
  apply ne_of_lt
  have hnull := NullMeasurableSet.iUnion (fun i => hband (H i))
  calc
    ∫⁻ x in K, ENNReal.ofReal (R x) =
        ∫⁻ x in ⋃ i, band (H i), ENNReal.ofReal (R x) ∂(volume.restrict K) := by
      rw [← lintegral_indicator₀ hnull]
      exact lintegral_congr_ae (hcover.mono fun x hx =>
        (indicator_of_mem hx (fun y => ENNReal.ofReal (R y))).symm)
    _ ≤ ∑' i, ∫⁻ x in band (H i), ENNReal.ofReal (R x) ∂(volume.restrict K) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal
        (C * (H i ^ (-1 / 2 : ℝ) + H i ^ (-1 : ℝ) + ω (H i ^ (1 / (2 * p))) ^ q)) := by
      apply tsum_le_tsum
      intro i
      dsimp only
      rw [Measure.restrict_restrict₀ (hband _), inter_comm]
      exact hbound _ (hH i)
    _ < ⊤ := hsum

end PLaplace.Paper

end
