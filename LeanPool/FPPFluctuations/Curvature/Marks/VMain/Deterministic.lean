/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Marks.VMain.Crossing
import LeanPool.FPPFluctuations.Curvature.Marks.VMain.TubeAgreement
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Scale
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The deterministic core of the channel proposition (pl:4597–4620). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter
open scoped NNReal

/-- On tests and joint success, one choice prescribes the given channel in every environment. -/
private theorem channel_eventual_error_decay {A₂ C ρ ε : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 6 * Real.log x ^ A₂ * (C * x ^ (-ρ)) ≤ ε := by
  have hh := (isLittleO_log_rpow_rpow_atTop A₂ hρ).bound
    (show 0 < ε / (6 * C) by positivity)
  filter_upwards [hh, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hxpos := (Real.exp_pos 1).trans_le hxe
  have hlog := (Real.le_log_iff_exp_le hxpos).mpr hxe
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
    (zero_le_one.trans hlog) _), abs_of_pos (Real.rpow_pos_of_pos hxpos _)] at hx
  rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, ← mul_div_assoc]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).2
  have hh' := mul_le_mul_of_nonneg_left hx (show 0 ≤ 6 * C by positivity)
  rw [← mul_assoc, mul_div_cancel₀ _ (show (6 * C : ℝ) ≠ 0 by positivity)] at hh'
  convert hh' using 1
  ring

private theorem channel_deterministic_width_budget {H K B₁ Qs Q α : ℝ}
    (hKreal : 0 < K) (hB₁ : 1 ≤ B₁) (hQ : 0 < Q)
    (hQsQ : Qs ≤ Q) (hαhalf : 1 / 2 ≤ α)
    (hKbig : 2 * (max 1 (10 * H)) ^ 2 ≤ K)
    (hrat' : Real.sqrt (α * K) ≤ K * Qs / Q) :
    let S := 4 * B₁ * K * Qs / Q
    10 * H ≤ S ∧ 4 * B₁ ≤ S ∧ S ≤ 4 * B₁ * K := by
  intro S
  have hKS : max 1 (10 * H) ≤ K * Qs / Q := by
    calc
      max 1 (10 * H) = Real.sqrt ((max 1 (10 * H)) ^ 2) :=
        (Real.sqrt_sq (zero_le_one.trans (le_max_left _ _))).symm
      _ ≤ Real.sqrt (α * K) := Real.sqrt_le_sqrt (by
        nlinarith only [hKbig, mul_nonneg (sub_nonneg.mpr hαhalf) hKreal.le])
      _ ≤ _ := hrat'
  have hSred : S = (4 * B₁) * (K * Qs / Q) := by
    change 4 * B₁ * K * Qs / Q = _
    ring
  have hfour : 4 ≤ 4 * B₁ := by linarith only [hB₁]
  have hSfirst : 10 * H ≤ S := calc
    _ ≤ K * Qs / Q := (le_max_right _ _).trans hKS
    _ ≤ S := by
      rw [hSred]
      exact le_mul_of_one_le_left
        ((zero_le_one.trans (le_max_left _ _)).trans hKS) (by linarith only [hfour])
  have hSfour : 4 * B₁ ≤ S := by
    rw [hSred]
    exact le_mul_of_one_le_right (by positivity) ((le_max_left _ _).trans hKS)
  have hSupper : S ≤ 4 * B₁ * K := by
    apply (div_le_iff₀ hQ).2
    exact mul_le_mul_of_nonneg_left hQsQ (by positivity)
  exact ⟨hSfirst, hSfour, hSupper⟩

/-- The statement assumed as `h_tubeMin_target` in `channel_deterministic_of_inputs`. -/
private abbrev TubeMinTargetInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (D δ₀ : ℝ) (_hD : 2 ≤ D) (_hδ₀ : 0 < δ₀) (_hδ₀' : δ₀ < 1)
    (c₁ A A₂ D₁ : ℝ) (_hc₁ : 0 < c₁) (_hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (_hD₁ : 1 ≤ D₁),
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ, ∀ (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1),
      ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) ω ω' →
      ∀ (f : ℝ → ℝ) (b : ℝ), (∀ a ∈ Set.Icc (0 : ℝ) α, |f a| ≤ D) →
        LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α) → |b| ≤ D →
        ∀ j : ℕ, j ≤ K →
          let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
          let σ := (-S + b) * scaleR μ r t
          let U := fun i : ℕ => tubeMin μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K i f
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) ω ω'
              (curveChoice α K f (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t)
                (strengthRule μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K f
                  (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
                  (scaleW μ r t) σ ω ω' i)))
          ∃ u : ℝ, U j = (u : EReal) ∧
            |u - σ * j / K| ≤ 3 * B₂ * scaleR μ (shortLen (k ^ 19) ℓ K) t

/-- The statement assumed as `h_channelChoice_forces` in `channel_deterministic_of_inputs`. -/
private abbrev ChannelChoiceForcesInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (D δ₀ H ε : ℝ) (_hD : 2 ≤ D) (_hδ₀ : 0 < δ₀) (_hδ₀' : δ₀ < 1) (_hH : D + 1 ≤ H)
    (_hε : 0 < ε) (_hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (_hc₁ : 0 < c₁) (_hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (_hD₁ : 1 ≤ D₁),
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ, ∀ (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1),
      ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) ω ω' →
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        let w := scaleW μ (shortLen (k ^ 19) ℓ K) t
        let R := D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t
        let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
        let Ach := channelChoice μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K w R (scaleW μ r t) S f b ω ω'
        let ω₁ := gluedField t (k ^ 19) i₀ y₀ ℓ K w R ω ω' Ach
        IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K w R (scaleW μ r t) D Ach ∧
        ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
          IsLayeredWalk (k ^ 19) i₀ (i₀ + ℓ) p →
          VisitsBox (k ^ 19) (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1 w R) p →
          reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t ≤ -S + H →
          channelTime (k ^ 19) r i₀ u ≤ ε ∧ α - ε ≤ channelTime (k ^ 19) r i₀ v ∧
          ∃ l, (∀ z ∈ p.support,
              |channelHeight μ t r (k ^ 19) i₀ y₀ z - f l (channelTime (k ^ 19) r i₀ z)| ≤ ε) ∧
            -S + b l - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t

/-- The conclusion of `channel_deterministic_of_inputs`. -/
private abbrev ChannelDeterministicOfInputsConclusion (μ : PtNorm 1) (h₀ : ℝ) (m : ℕ)
    (D δ₀ H ε : ℝ) (c₁ A A₂ D₁ : ℝ) : Prop :=
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ,
      10 * H ≤ 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ∧
      4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ 4 * B₁ * K ∧
      ∀ (ω : Fin m → Config 1) (ω' : Fin m → ℕ × ℤ × Fin 2 → Config 1),
      (∀ κ, ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ)) →
      (∀ κ κ', ∀ e ∈ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D, ω κ e = ω κ' e) →
      (∀ κ κ', ∀ c ∈ channelCands K (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D,
        ∀ e ∈ edgesWithin (k ^ 19) (candidateBox t (k ^ 19) i₀ y₀ ℓ K c.1 c.2.1
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)),
        ω' κ c e = ω' κ' c e) →
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        ∃ Ach : Finset (ℕ × ℤ × Fin 2),
          IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
            (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D Ach ∧
          ∀ κ, ChannelPrescribes μ t r α
            (4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t) H ε (k ^ 19) i₀ ℓ y₀
            f b (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1
              (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t))
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ) Ach)

/-- The proof of `channel_deterministic_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem channel_deterministic_of_inputs_core (h_tubeMin_target : TubeMinTargetInput)
    (h_channelChoice_forces : ChannelChoiceForcesInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (m : ℕ) (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20) (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂)
    (hD₁ : 1 ≤ D₁) :
    ChannelDeterministicOfInputsConclusion μ h₀ m D δ₀ H ε c₁ A A₂ D₁ := by
  unfold ChannelDeterministicOfInputsConclusion
  obtain ⟨Ct, hCt, Kt, htube⟩ :=
    h_tubeMin_target F hU P hP μ hμ h₀ hh₀ hh₀' D δ₀ hD hδ₀ hδ₀' c₁ A A₂ D₁ hc₁ hA hA₂ hD₁
  obtain ⟨Cf, hCf, Kf, hforce⟩ := h_channelChoice_forces F hU P hP μ hμ h₀ hh₀ hh₀' D δ₀ H ε hD
    hδ₀ hδ₀' hH hε hε' c₁ A A₂ D₁ hc₁ hA hA₂ hD₁
  obtain ⟨C, ρ, hC, hρ, hunits⟩ := channel_units F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨cR, hcR, hgrow⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hD₀ : 0 ≤ D := by linarith only [hD]
  obtain ⟨Kg, hgeom⟩ := tubes_scale_threshold hC hρ hD₀ (zero_le_one.trans hD₁) hδ₀ hA
  have hdecay := channel_eventual_error_decay (A₂ := A₂) hC hρ hε
  obtain ⟨Ke, hKe⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hdecay)
  let N := max (max Kt Kf) (max Kg (max Ke ⌈2 * (max 1 (10 * H)) ^ 2⌉₊))
  refine ⟨max Ct Cf, (hCt.trans (le_max_left _ _)), N, ?_⟩
  intro K hK dyadic H₁ B₁ B₂ hh₁ hb₁ hb₂ hb₂max
  have hKt : Kt ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hKf : Kf ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hKg : Kg ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hKedd : max Ke ⌈2 * (max 1 (10 * H)) ^ 2⌉₊ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  obtain ⟨hKpos, hPK, _, hsmall⟩ := hgeom K hKg
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKone : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hpk : 0 ≤ Real.log K ^ A := (zero_le_one.trans hPK)
  have hBpk : Real.log K ^ A ≤ B₁ :=
    (le_mul_of_one_le_left hpk (hCt.trans (le_max_left _ _))).trans (hh₁.trans hb₁)
  have hB₁ : 1 ≤ B₁ := hPK.trans hBpk
  have hB₂ : 0 ≤ B₂ := (mul_nonneg (by norm_num) (zero_le_one.trans hB₁)).trans hb₂
  obtain ⟨kt, hkt⟩ := htube K hKt dyadic H₁ B₁ B₂
    ((mul_le_mul_of_nonneg_right (le_max_left Ct Cf) hpk).trans hh₁) hb₁ hb₂ hb₂max
  obtain ⟨kf, hkf⟩ := hforce K hKf dyadic H₁ B₁ B₂
    ((mul_le_mul_of_nonneg_right (le_max_right Ct Cf) hpk).trans hh₁) hb₁ hb₂ hb₂max
  obtain ⟨ku, hku⟩ := hunits K dyadic 8
  have hkGrow : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨kw, hkw⟩ := eventually_atTop.mp (hkGrow.eventually_ge_atTop (1 / cR))
  refine ⟨max (max kt kf) (max ku (max kw 8)), ?_⟩
  intro k hk t ht r hr α hα i₀ ℓ hℓ hdiv y₀
  have hkt' : kt ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkf' : kf ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hku' : ku ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkw' : kw ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    hk))
  have hk8 : 8 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    hk))
  let L := k ^ 19
  let s := shortLen L ℓ K
  let Q := scaleR μ r t
  let Qs := scaleR μ s t
  let w := scaleW μ s t
  let W := scaleW μ r t
  let S := 4 * B₁ * K * Qs / Q
  obtain ⟨_, hsK, hrat, hrat'⟩ := hku k hku' t ht r hr α hα ℓ hℓ
  change (s : ℝ) * K = α * r at hsK
  change Qs / Q ≤ _ at hrat
  change _ ≤ (K : ℝ) * Qs / Q at hrat'
  have hL : k ≤ L := by
    calc
      k = k ^ (1 : ℕ) := (pow_one k).symm
      _ ≤ L := pow_le_pow_right₀ (by omega) (by decide)
  obtain ⟨a, _, her, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hrp : (0 : ℝ) < r := by
    have hrn : 0 < r := by rw [her]; exact Nat.mul_pos (by positivity) (by omega)
    exact_mod_cast hrn
  have hαhalf : (1 / 2 : ℝ) ≤ α := by rcases hα with rfl | rfl <;> norm_num
  have hαone : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  have hαpos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hαhalf
  have hsn : 0 < s := by
    have hh : (0 : ℝ) < (s : ℝ) * K := hsK ▸ mul_pos hαpos hrp
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hh hKreal.le)
  have hks : k ≤ s := hL.trans (by
    change L ≤ (ℓ / K) * L
    have hz : 1 ≤ ℓ / K := by
      by_contra! h
      exact hsn.ne' (by simp only [s, shortLen, Nat.lt_one_iff.mp h, zero_mul])
    simpa only [one_mul] using Nat.mul_le_mul_right L hz)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hsn
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hsn
  have hsr : (s : ℝ) ≤ r := calc
    (s : ℝ) = s * 1 := (mul_one _).symm
    _ ≤ s * K := mul_le_mul_of_nonneg_left hKone hspos.le
    _ = α * r := hsK
    _ ≤ r := mul_le_of_le_one_left hrp.le hαone
  have hQs1 : 1 ≤ Qs := calc
    _ ≤ cR * (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_comm cR]
      exact (div_le_iff₀ hcR).mp (hkw k hkw')
    _ ≤ cR * (s : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hks) (by
        norm_num)) hcR.le
    _ ≤ _ := (hgrow t ht s s hs1 le_rfl).2.2
  have hQsp : 0 < Qs := zero_lt_one.trans_le hQs1
  have hQsQ : Qs ≤ Q := scaleR_mono μ hspos hsr t
  have hQ : 0 < Q := hQsp.trans_le hQsQ
  obtain ⟨hwlo, hwhi, hwbox, hwconn⟩ := tubes_width_bounds hKreal hαpos hQ hQsp hrat hrat' hD₀
    hδ₀'.le hPK hsmall
  have hw1 : 1 ≤ w := by change 1 ≤ Qs ^ 2; nlinarith only [hQs1]
  have hWpos : 0 < W := by change 0 < Q ^ 2; positivity
  have hKbig : 2 * (max 1 (10 * H)) ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hKedd)
  obtain ⟨hSfirst, hSfour, hSupper⟩ :=
    channel_deterministic_width_budget hKreal hB₁ hQ hQsQ hαhalf hKbig hrat'
  have hεH : ε ≤ H - D := by linarith only [hε', hδ₀', hH]
  have hSgap : Real.log K ^ A + D + ε < S := by
    linarith only [hSfirst, hSfour, hBpk, hH, hD, hεH, hB₁]
  have herr : 3 * B₂ * Qs ≤ ε / 2 * Q := by
    have hbound := hKe K ((le_max_left _ _).trans hKedd)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hb₂max (by norm_num : (0 : ℝ) ≤ 6)) hrat
      (div_nonneg hQsp.le hQ.le) (by positivity)
    have hh := h1.trans hbound
    rw [← mul_div_assoc, div_le_iff₀ hQ] at hh
    linarith only [hh]
  refine ⟨hSfirst, hSupper, ?_⟩
  intro ω ω' hsuccess hag hnew c f b hdata
  by_cases hm : m = 0
  · subst m
    refine ⟨∅, ⟨Finset.empty_subset _, ?_, ?_⟩, fun κ => κ.elim0⟩
    · simp
    · simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let κ₀ : Fin m := ⟨0, hmpos⟩
  let T (κ : Fin m) : RunSetup c :=
    ⟨⟨μ, t, r, α, δ₀, L, i₀, ℓ, y₀, K, D, c₁, Real.log K ^ A, w, D₁ * w, Qs,
      H₁, B₁, B₂, fun m => scaleR μ (m * (s : ℝ)) t, f ⟨0, hdata.1⟩, ω κ, ω' κ⟩, f, b, S⟩
  have hfit (κ) (l) : ((T κ).tube l).Fits := by
    refine ⟨by change 1 ≤ L; omega, hKpos, hαpos, hrp, hsK, hk8.trans hks, hδ₀'.le,
      hD₀, hw1, hWpos, hwhi, hwlo, ?_, ?_, hwconn, hdata.2.2.1 l, hdata.2.2.2.1 l⟩
    · change 1 / 2 ≤ D₁ * w
      exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le hD₁ hw1)
    · change D₁ * w + (D + 1 / 2) * w ≤ δ₀ / 10 * W
      rw [← add_mul, ← add_assoc]
      exact hwbox
  have hcut (κ) (l) : ((T κ).tube l).cut K = i₀ + ℓ := by
    have hd : K ∣ ℓ := (dvd_mul_left K (2 ^ 8)).trans hdiv
    change i₀ + ((K * (ℓ / K) : ℕ) : ℤ) = i₀ + ℓ
    rw [Nat.mul_div_cancel' hd]
  have hchoices (κ) : (T κ₀).choice = (T κ).choice := by
    rw [(T κ₀).runs_choice_eq, (T κ).runs_choice_eq]
    change Finset.univ.biUnion _ = Finset.univ.biUnion _
    congr 1
    funext l
    exact congrArg (curveChoice α K (f l) w W)
      (vmain_ruleList_eq (hfit κ₀ l) (hcut κ₀ l) (hag κ₀ κ) (hnew κ₀ κ) ((T κ₀).target l) le_rfl)
  have hforced (κ) :=
    hkf k hkf' t ht r hr α hα i₀ ℓ hℓ hdiv y₀ (ω κ) (ω' κ) (hsuccess κ) c f b hdata
  refine ⟨(T κ₀).choice, ?_, ?_⟩
  · rw [(T κ₀).runs_choice_eq]
    exact (hforced κ₀).1
  · intro κ
    rw [hchoices κ]
    constructor
    · intro l
      have hf := hforced κ
      have hc : IsChannelChoice t L i₀ y₀ ℓ K w (D₁ * w) W D (T κ).choice := by
        rw [(T κ).runs_choice_eq]
        exact hf.1
      have hQm : 0 < (T κ).base.Qm K ∧ (T κ).base.Qm K ≤ Q := by
        change 0 < scaleR μ (K * (s : ℝ)) t ∧ scaleR μ (K * (s : ℝ)) t ≤ Q
        rw [mul_comm (K : ℝ), hsK]
        have hprod := mul_pos hαpos hrp
        have hshort : (s : ℝ) ≤ α * r := by
          rw [← hsK]
          exact le_mul_of_one_le_right hspos.le hKone
        exact ⟨hQsp.trans_le (scaleR_mono μ hspos hshort t),
          scaleR_mono μ hprod (mul_le_of_le_one_left hrp.le hαone) t⟩
      have hmin : ((T κ).tube l).value ((T κ).schedule l) K ≤
          (((T κ).target l + ε / 2 * Q : ℝ) : EReal) := by
        obtain ⟨u, hu, he⟩ := hkt k hkt' t ht r hr α hα i₀ ℓ hℓ hdiv y₀ (ω κ) (ω' κ)
          (hsuccess κ) (f l) (b l) (hdata.2.2.1 l) (hdata.2.2.2.1 l) (hdata.2.2.2.2.2 l) K le_rfl
        simp only [mul_div_cancel_right₀ _ hKreal.ne'] at he
        change ((T κ).tube l).value (((T κ).tube l).tubesRuleSchedule ((T κ).target l)) K ≤ _
        rw [TubeSetup.value, TubeSetup.field, TubeSetup.tubes_rule_choices]
        change tubeMin μ t r α δ₀ L i₀ ℓ y₀ K K (f l)
          (gluedField t L i₀ y₀ ℓ K w (D₁ * w) (ω κ) (ω' κ)
            (curveChoice α K (f l) w W (((T κ).tube l).tubesRuleList ((T κ).target l) K))) ≤ _
        have heq : tubeMin μ t r α δ₀ L i₀ ℓ y₀ K K (f l)
          (gluedField t L i₀ y₀ ℓ K w (D₁ * w) (ω κ) (ω' κ)
            (curveChoice α K (f l) w W (((T κ).tube l).tubesRuleList ((T κ).target l) K))) =
              (u : EReal) := hu
        rw [heq, EReal.coe_le_coe_iff]
        change |u - (T κ).target l| ≤ _ at he
        linarith only [(abs_le.mp he).2, herr]
      exact vmain_crossing (T κ) hε hεH (by linarith only [hε', hδ₀]) hδ₀ (hfit κ) hdata.2.2.2.2.1
        hQ hpk hc₁.le hSgap hdata.2.2.2.2.2 hQm (hcut κ l) (hsuccess κ).1 hc l hmin (by
          rw [(T κ).runs_choice_eq]
          intro u v p hp hv hpc
          rw [TubeSetup.cost, RunSetup.field, (T κ).runs_choice_eq] at hpc
          obtain ⟨_, _, l', hl', _⟩ := hf.2 u v p hp hv hpc
          exact ⟨l', hl'⟩)
    · rw [(T κ).runs_choice_eq]
      exact (hforced κ).2

theorem channel_deterministic_of_inputs
    (h_tubeMin_target : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (D δ₀ : ℝ) (_hD : 2 ≤ D) (_hδ₀ : 0 < δ₀) (_hδ₀' : δ₀ < 1)
    (c₁ A A₂ D₁ : ℝ) (_hc₁ : 0 < c₁) (_hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (_hD₁ : 1 ≤ D₁),
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ, ∀ (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1),
      ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) ω ω' →
      ∀ (f : ℝ → ℝ) (b : ℝ), (∀ a ∈ Set.Icc (0 : ℝ) α, |f a| ≤ D) →
        LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α) → |b| ≤ D →
        ∀ j : ℕ, j ≤ K →
          let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
          let σ := (-S + b) * scaleR μ r t
          let U := fun i : ℕ => tubeMin μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K i f
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) ω ω'
              (curveChoice α K f (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t)
                (strengthRule μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K f
                  (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
                  (scaleW μ r t) σ ω ω' i)))
          ∃ u : ℝ, U j = (u : EReal) ∧
            |u - σ * j / K| ≤ 3 * B₂ * scaleR μ (shortLen (k ^ 19) ℓ K) t)
    (h_channelChoice_forces : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (D δ₀ H ε : ℝ) (_hD : 2 ≤ D) (_hδ₀ : 0 < δ₀) (_hδ₀' : δ₀ < 1) (_hH : D + 1 ≤ H)
    (_hε : 0 < ε) (_hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (_hc₁ : 0 < c₁) (_hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (_hD₁ : 1 ≤ D₁),
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ, ∀ (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1),
      ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) ω ω' →
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        let w := scaleW μ (shortLen (k ^ 19) ℓ K) t
        let R := D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t
        let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
        let Ach := channelChoice μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K w R (scaleW μ r t) S f b ω ω'
        let ω₁ := gluedField t (k ^ 19) i₀ y₀ ℓ K w R ω ω' Ach
        IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K w R (scaleW μ r t) D Ach ∧
        ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
          IsLayeredWalk (k ^ 19) i₀ (i₀ + ℓ) p →
          VisitsBox (k ^ 19) (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1 w R) p →
          reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t ≤ -S + H →
          channelTime (k ^ 19) r i₀ u ≤ ε ∧ α - ε ≤ channelTime (k ^ 19) r i₀ v ∧
          ∃ l, (∀ z ∈ p.support,
              |channelHeight μ t r (k ^ 19) i₀ y₀ z - f l (channelTime (k ^ 19) r i₀ z)| ≤ ε) ∧
            -S + b l - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (m : ℕ) (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ,
      10 * H ≤ 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ∧
      4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ 4 * B₁ * K ∧
      ∀ (ω : Fin m → Config 1) (ω' : Fin m → ℕ × ℤ × Fin 2 → Config 1),
      (∀ κ, ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ)) →
      (∀ κ κ', ∀ e ∈ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D, ω κ e = ω κ' e) →
      (∀ κ κ', ∀ c ∈ channelCands K (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D,
        ∀ e ∈ edgesWithin (k ^ 19) (candidateBox t (k ^ 19) i₀ y₀ ℓ K c.1 c.2.1
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)),
        ω' κ c e = ω' κ' c e) →
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        ∃ Ach : Finset (ℕ × ℤ × Fin 2),
          IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
            (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D Ach ∧
          ∀ κ, ChannelPrescribes μ t r α
            (4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t) H ε (k ^ 19) i₀ ℓ y₀
            f b (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1
              (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t))
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ) Ach) :=
  channel_deterministic_of_inputs_core h_tubeMin_target h_channelChoice_forces F hU P hP μ hμ h₀
    hh₀ hh₀' m D δ₀ H ε hD hδ₀ hδ₀' hH hε hε' c₁ A A₂ D₁ hc₁ hA hA₂ hD₁

end FPPCurvature
