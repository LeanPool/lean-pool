/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Completion
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Scale
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.SingleRun
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.ScaleRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CM-RUNS, forcing a competing walk into one prescribed channel (pl:4564–4619). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory
open scoped NNReal

private theorem runs_short_block_span {m K : ℕ} {s r α : ℝ} (hmK : m ≤ K)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hα : α ≤ 1) (hsK : s * (K : ℝ) = α * r) :
    (m : ℝ) * s ≤ r := calc
  _ ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmK) hs
  _ = α * r := by rw [mul_comm]; exact hsK
  _ ≤ _ := mul_le_of_le_one_left hr hα

private theorem runs_loss_budget {B₂ B₁ Qs Q ratio η : ℝ}
    (hB₂ : 0 ≤ B₂) (hB : B₂ ≤ B₁) (hQs : 0 < Qs) (hQ : 0 < Q)
    (hr : Qs / Q ≤ ratio) (hbound : 8 * B₁ * ratio ≤ η) :
    8 * B₂ * (Qs / Q) ≤ η := by
  have h := mul_le_mul hB hr (div_nonneg hQs.le hQ.le) (hB₂.trans hB)
  linarith only [h, hbound]

/-- The statement assumed as `h_channel_units` in `channelChoice_forces_of_inputs`. -/
private abbrev ChannelUnitsInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ K : ℕ, (∃ a : ℕ, K = 2 ^ a) → ∀ b : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k
      →
        ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
        ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
          2 ^ b * K ∣ ℓ ∧
          ((shortLen (k ^ 19) ℓ K : ℕ) : ℝ) * K = α * r ∧
          scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ C * (K : ℝ) ^ (-ρ) ∧
          Real.sqrt (α * K) ≤ K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t

/-- The statement assumed as `h_scaleR_growth` in `channelChoice_forces_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_tubeMin_target` in `channelChoice_forces_of_inputs`. -/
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

/-- The conclusion of `channelChoice_forces_of_inputs`. -/
private abbrev ChannelChoiceForcesOfInputsConclusion (μ : PtNorm 1) (h₀ : ℝ)
    (D δ₀ H ε : ℝ) (c₁ A A₂ D₁ : ℝ) : Prop :=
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

private theorem channelChoice_forces_of_inputs_core_hshort (μ : PtNorm (1 : ℕ))
    (D δ₀ H ε c₁ A D₁ Cg : ℝ) (hCg : (0 : ℝ) < Cg)
    (hgrow : ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → Cg * (s / r) ^ (1 / 10
        : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ Cg * s ^ (1
        / 4 : ℝ) ≤ scaleR μ s t) (_Kt ku : ℕ) :
    let M : ℝ := H + (2 : ℝ) * D + (10 : ℝ)
    let ξ : ℝ := ε / (4 : ℝ)
    let η : ℝ := min (1 / 2 : ℝ) (min (ε / (10 : ℝ)) (min (δ₀ / (60 : ℝ)) (min (c₁ * ξ / (H + (2 :
        ℝ) * D + (7 : ℝ))) (c₁ * (δ₀ / (20 : ℝ)) / (M + (3 : ℝ))))))
    ∀ (_Kg : ℕ) (_Kn : ℕ) (K : ℕ) (_hdyadic : ∃ (b : ℕ), K = (2 : ℕ) ^ b) (H₁ : ℝ) (B₁ : ℝ)
        (B₂ : ℝ),
    let PK : ℝ := Real.log (↑K : ℝ) ^ A
    ∀ (_hKpos : (0 : ℕ) < K) (_hPK : (1 : ℝ) ≤ Real.log (↑K : ℝ) ^ A)
      (_hsmallError : Real.log (↑K : ℝ) ^ A * (Cg⁻¹ * (↑K : ℝ) ^ (-(1 / 40 : ℝ))) ≤ η)
      (_hKpos' : (0 : ℝ) < (↑K : ℝ)) (_hKone : (1 : ℝ) ≤ (↑K : ℝ)) (k₁ : ℕ) (k₂ : ℕ) (k : ℕ)
      (_hk : max (max (8 : ℕ) ku) (max k₁ k₂) ≤ k) (t : ℝ) (_ht : |t| ≤ (1 : ℝ)) (r : ℕ) (α : ℝ)
      (_hα : α = (1 : ℝ) ∨ α = (1 / 2 : ℝ)) (i₀ : ℤ) (ℓ : ℕ)
      (_hℓ : (↑ℓ : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ) = α * (↑r : ℝ)) (y₀ : ℤ) (ω : Config (1 : ℕ))
      (ω' : ℕ × ℤ × Fin (2 : ℕ) → Config (1 : ℕ)) (c : ℕ) (f : Fin c → ℝ → ℝ) (_b : Fin c → ℝ),
    let L : ℕ := k ^ (19 : ℕ)
    let s : ℕ := shortLen L ℓ K
    let Q : ℝ := scaleR μ (↑r : ℝ) t
    let Qs : ℝ := scaleR μ (↑s : ℝ) t
    let w : ℝ := scaleW μ (↑s : ℝ) t
    ∀ (_hsK : (↑(shortLen (k ^ (19 : ℕ)) ℓ K) : ℝ) * (↑K : ℝ) = α * (↑r : ℝ))
      (_hrat' : √(α * (↑K : ℝ)) ≤ (↑K : ℝ) * scaleR μ (↑(shortLen (k ^ (19 : ℕ)) ℓ K) : ℝ) t /
          scaleR μ (↑r : ℝ) t) (_hk8 : (8 : ℕ) ≤ k) (_hkL : k ≤ L) (j : ℕ)
      (_her : r = (2 : ℕ) ^ j * k ^ (19 : ℕ)) (_hrp : (0 : ℝ) < (↑r : ℝ)) (_hαp : (0 : ℝ) < α)
      (_hαone : α ≤ (1 : ℝ)) (_hsp : (0 : ℕ) < s) (_hs1 : (1 : ℝ) ≤ (↑s : ℝ))
      (_hsr : (↑s : ℝ) ≤ (↑r : ℝ)) (_hQp : (0 : ℝ) < Q) (hc₀ : (1 : ℕ) ≤ c),
    let B : TubeSetup := TubeSetup.mk μ t (↑r : ℝ) α δ₀ L i₀ ℓ y₀ K D c₁ PK w (D₁ * w) Qs H₁ B₁ B₂
        (fun (m : ℕ) ↦ scaleR μ ((↑m : ℝ) * (↑s : ℝ)) t) (f (Fin.mk (0 : ℕ) hc₀)) ω ω'
    ∀ (m : ℕ) (_hm : (1 : ℕ) ≤ m) (_hmK : m ≤ K) (_hmshort : B.shortSpan m),
    PK * B.gapScale m ≤ η := by
  intro M ξ η Kg Kn K hdyadic H₁ B₁ B₂ PK hKpos hPK hsmallError hKpos' hKone k₁ k₂ k hk t ht r α
    hα i₀ ℓ hℓ y₀ ω ω' c f b L s Q Qs w hsK hrat' hk8 hkL j her hrp hαp hαone hsp hs1 hsr hQp hc₀
      B m hm hmK hmshort
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsm : (s : ℝ) ≤ m * s := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hm)
  have hmsr := runs_short_block_span hmK (Nat.cast_nonneg s) hrp.le hαone hsK
  have hg := (hgrow t ht (m * (s : ℝ)) r (hs1.trans hsm) hmsr).1
  have hqm := runs_short_ratio_bound hCg hQp hKpos' (Nat.cast_pos.mpr hsp) hrp hm0 hαone hsK
    hmshort hg
  exact (mul_le_mul_of_nonneg_left hqm (zero_le_one.trans hPK)).trans hsmallError

/-- The proof of `channelChoice_forces_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem channelChoice_forces_of_inputs_core (h_channel_units : ChannelUnitsInput)
    (h_scaleR_growth : ScaleRGrowthInput) (h_tubeMin_target : TubeMinTargetInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H) (hε : 0 < ε) (hε' : ε < δ₀ / 20) (c₁ A A₂ D₁ : ℝ)
    (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
    ChannelChoiceForcesOfInputsConclusion μ h₀ D δ₀ H ε c₁ A A₂ D₁ := by
  unfold ChannelChoiceForcesOfInputsConclusion
  obtain ⟨Cg, hCg, hgrow⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨C, ρ, hC, hρ, hunits⟩ := h_channel_units F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Cs, hCs, Kt, hKt⟩ := h_tubeMin_target F hU P hP μ hμ h₀ hh₀ hh₀'
    D δ₀ hD hδ₀ hδ₀' c₁ A A₂ D₁ hc₁ hA hA₂ hD₁
  obtain ⟨U, _, hunit⟩ := TubeSetup.tubes_tangent_unit_bound μ
  obtain ⟨ku, hku⟩ := runs_length_threshold hCg U
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hH₀ : 0 ≤ H := by linarith only [hH, hD]
  let M := H + 2 * D + 10
  have hM : 0 < M := by dsimp only [M]; linarith only [hH₀, hD]
  let ξ := ε / 4
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith only [hε]
  let η := min (1 / 2) (min (ε / 10) (min (δ₀ / 60)
    (min (c₁ * ξ / (H + 2 * D + 7)) (c₁ * (δ₀ / 20) / (M + 3)))))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hηε : η ≤ ε / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ₀ / 60 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηm : (M + 3 * η) * η ≤ c₁ * (δ₀ / 20) := by
    have hh : η ≤ c₁ * (δ₀ / 20) / (M + 3) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hh' := (le_div_iff₀ (by linarith only [hM] : 0 < M + 3)).1 hh
    calc
      _ ≤ (M + 3) * η := mul_le_mul_of_nonneg_right (by linarith only [hη₁]) hη.le
      _ ≤ _ := by linarith only [hh']
  have hηmotion : (H + 2 * D + 7 * η) * η ≤ c₁ * ξ := by
    have hh : η ≤ c₁ * ξ / (H + 2 * D + 7) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh' := (le_div_iff₀ (by linarith only [hH₀, hD] : 0 < H + 2 * D + 7)).1 hh
    calc
      _ ≤ (H + 2 * D + 7) * η := mul_le_mul_of_nonneg_right (by linarith only [hη₁]) hη.le
      _ ≤ _ := by linarith only [hh']
  let δ := min δ₀ (10 * η)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hδη : δ / 10 ≤ η := by
    have hd : δ ≤ 10 * η := min_le_right _ _
    linarith only [hd]
  obtain ⟨Kg, hKg⟩ := tubes_scale_threshold hC hρ hD₀ (zero_le_one.trans hD₁) hδ hA
  obtain ⟨Kn, hKn⟩ := runs_numeric_threshold (A := A) (A₂ := A₂) (D := D) (M := M)
    hρ hC (inv_pos.mpr hCg) hη
  refine ⟨Cs, hCs, max Kt (max Kg Kn), ?_⟩
  intro K hK hdyadic H₁ B₁ B₂ hH₁ hB₁ hB₂ hB₂max
  let PK := Real.log K ^ A
  obtain ⟨hKpos, hPK, _, hsmall⟩ := hKg K ((le_max_left Kg Kn).trans ((le_max_right Kt _).trans hK))
  obtain ⟨hK16, hsmallLoss, hsmallError, hsmallTime, hlong⟩ :=
    hKn K ((le_max_right Kg Kn).trans ((le_max_right Kt _).trans hK))
  have hKpos' : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hKone : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hPB : PK ≤ B₁ := ((le_mul_of_one_le_left (zero_le_one.trans hPK) hCs).trans hH₁).trans hB₁
  have hB₂₀ : 0 ≤ B₂ := by linarith only [hPK, hPB, hB₂]
  obtain ⟨k₁, hk₁⟩ := hunits K hdyadic 8
  obtain ⟨k₂, hk₂⟩ := hKt K ((le_max_left Kt _).trans hK) hdyadic H₁ B₁ B₂ hH₁ hB₁ hB₂ hB₂max
  refine ⟨max (max 8 ku) (max k₁ k₂), ?_⟩
  intro k hk t ht r hr α hα i₀ ℓ hℓ hdiv y₀ ω ω' hsuccess c f b hdata
  let L := k ^ 19
  let s := shortLen L ℓ K
  let Q := scaleR μ r t
  let Qs := scaleR μ s t
  let w := scaleW μ s t
  let W := scaleW μ r t
  let S := 4 * B₁ * K * Qs / Q
  obtain ⟨_, hsK, hrat, hrat'⟩ := hk₁ k ((le_max_left k₁ k₂).trans ((le_max_right _ _).trans hk))
    t ht r hr α hα ℓ hℓ
  have hk8 : 8 ≤ k := (le_max_left 8 ku).trans ((le_max_left _ _).trans hk)
  have hkL : k ≤ L := by
    calc
      k = k ^ (1 : ℕ) := (pow_one k).symm
      _ ≤ L := pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : 1 ≤ 19)
  obtain ⟨j, _, her, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hrp : (0 : ℝ) < r := by
    have hrn : 0 < r := by rw [her]; exact Nat.mul_pos (by positivity) (by omega)
    exact_mod_cast hrn
  have hαp : 0 < α := by rcases hα with rfl | rfl <;> norm_num
  have hαone : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  have hαhalf : (1 / 2 : ℝ) ≤ α := by rcases hα with rfl | rfl <;> norm_num
  have hsp : 0 < s := by
    have hh : (0 : ℝ) < (s : ℝ) * K := hsK ▸ mul_pos hαp hrp
    exact Nat.cast_pos.mp (pos_of_mul_pos_left hh hKpos'.le)
  have hks : k ≤ s := hkL.trans (by
    change L ≤ (ℓ / K) * L
    have hpos : 1 ≤ ℓ / K := by
      by_contra! h
      have hh : ℓ / K = 0 := Nat.lt_one_iff.mp h
      exact (Nat.ne_of_gt hsp) (by simp only [s, shortLen, hh, zero_mul])
    simpa only [one_mul] using Nat.mul_le_mul_right L hpos)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hsp
  have hsr : (s : ℝ) ≤ r := calc
    (s : ℝ) = s * 1 := (mul_one _).symm
    _ ≤ s * K := mul_le_mul_of_nonneg_left hKone (Nat.cast_nonneg _)
    _ = α * r := hsK
    _ ≤ r := mul_le_of_le_one_left hrp.le hαone
  have hQsU : max 1 U ≤ Qs := calc
    _ ≤ Cg * (k : ℝ) ^ (1 / 4 : ℝ) := hku k ((le_max_right 8 ku).trans ((le_max_left _ _).trans hk))
    _ ≤ Cg * (s : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hks) (by
      norm_num)) hCg.le
    _ ≤ _ := (hgrow t ht s s hs1 le_rfl).2.2
  have hQs1 : 1 ≤ Qs := (le_max_left 1 U).trans hQsU
  have hQsp : 0 < Qs := zero_lt_one.trans_le hQs1
  have hQp : 0 < Q := (mul_pos hCg (Real.rpow_pos_of_pos hrp _)).trans_le
    (hgrow t ht s r hs1 hsr).2.2
  have hQm (m : ℕ) (hm : 1 ≤ m) :
      0 < scaleR μ (m * (s : ℝ)) t ∧ scaleR μ (m * (s : ℝ)) t ≤ Real.sqrt m * Qs := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsle : (s : ℝ) ≤ m * s := le_mul_of_one_le_left (Nat.cast_nonneg _) hm'
    obtain ⟨_, hi, hlo⟩ := hgrow t ht s (m * (s : ℝ)) hs1 hsle
    rw [mul_div_cancel_right₀ _ (show (s : ℝ) ≠ 0 by positivity)] at hi
    exact ⟨(mul_pos hCg (Real.rpow_pos_of_pos (by positivity) _)).trans_le hlo, hi⟩
  obtain ⟨hwlo, hwhi, hwbox, hwconn⟩ := tubes_width_bounds hKpos' hαp hQp hQsp hrat hrat' hD₀
    (hδle.trans hδ₀'.le) hPK hsmall
  have hw1 : 1 ≤ w := by change 1 ≤ Qs ^ 2; nlinarith only [hQs1]
  have hWpos : 0 < W := by change 0 < Q ^ 2; positivity
  obtain ⟨hc₀, hc₂, hf, hfl, hsep, hb⟩ := hdata
  let B : TubeSetup := ⟨μ, t, r, α, δ₀, L, i₀, ℓ, y₀, K, D, c₁, PK, w, D₁ * w, Qs,
    H₁, B₁, B₂, fun m => scaleR μ (m * (s : ℝ)) t, f ⟨0, hc₀⟩, ω, ω'⟩
  let T : RunSetup c := ⟨B, f, b, S⟩
  have hbox : D₁ * w + (D + 1 / 2) * w ≤ δ / 10 * W := by
    rw [← add_mul, ← add_assoc]
    exact hwbox
  have hfits (l : Fin c) : (T.tube l).Fits := by
    refine ⟨by change 1 ≤ L; omega, hKpos, hαp, hrp, hsK, hk8.trans hks, hδ₀'.le, hD₀, hw1,
      hWpos, hwhi, hwlo, ?_, ?_, ?_, hf l, hfl l⟩
    · change 1 / 2 ≤ D₁ * w
      exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le hD₁ hw1)
    · exact hbox.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδle (by norm_num))
    hWpos.le)
    · exact hwconn.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδle (by norm_num))
    hWpos.le)
  have hS : T.S = B.missedCharge * K := by
    change S = (4 * B₁ * (Qs / Q)) * K
    dsimp only [S]
    ring
  have hshort (m : ℕ) (hm : 1 ≤ m) (hmK : m ≤ K) (hmshort : B.shortSpan m) :
      PK * B.gapScale m ≤ η := by
    exact channelChoice_forces_of_inputs_core_hshort μ D δ₀ H ε c₁ A D₁ Cg hCg hgrow Kt ku Kg Kn K
      hdyadic H₁ B₁ B₂ hKpos hPK hsmallError hKpos' hKone k₁ k₂ k hk t ht r α hα i₀ ℓ hℓ y₀ ω ω' c
      f b hsK hrat' hk8 hkL j her hrp hαp hαone hsp hs1 hsr hQp hc₀ m hm hmK hmshort
  have hloss := runs_loss_budget hB₂₀ hB₂max hQsp hQp hrat hsmallLoss
  have hscales : B.RunScales η M := B.runs_scales_of_ratios hK16 hαhalf hQp (div_pos hQsp hQp)
    (fun m hm _ => (hQm m hm).1) (fun m hm _ => by
      change scaleR μ (m * (s : ℝ)) t / Q ≤ Real.sqrt m * (Qs / Q)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hQm m hm).2 hQp.le)
    hshort (by
      change Real.sqrt (α * K) ≤ K * (Qs / Q)
      rw [← mul_div_assoc]
      exact hrat') hPK hPB hB₂ hloss hsmallTime hD₀ hlong
  let val (l : Fin c) (j : ℕ) := (T.tube l).value (T.schedule l) j
  have hUval (l : Fin c) (j : ℕ) (hj : j ≤ K) : val l j = ((val l j).toReal : EReal) ∧
        |(val l j).toReal - T.target l * j / K| ≤ 3 * B₂ * Qs := by
    obtain ⟨u, hu, herr⟩ := hk₂ k ((le_max_right k₁ k₂).trans ((le_max_right _ _).trans hk))
      t ht r hr α hα i₀ ℓ hℓ hdiv y₀ ω ω' hsuccess (f l) (b l) (hf l) (hfl l) (hb l) j hj
    have he : val l j = (u : EReal) := by
      unfold val TubeSetup.value TubeSetup.field RunSetup.schedule
      rw [TubeSetup.tubes_rule_choices]
      exact hu
    rw [he, EReal.toReal_coe]
    exact ⟨rfl, herr⟩
  let R : RunAnalysis T η M := ⟨hfits, hsep, hδ₀, hc₂, hb, by change 2 ≤ L; omega, hαone, hαhalf,
    hKpos, hD, hη, hc₁, hscales, hS, hbox.trans (mul_le_mul_of_nonneg_right hδη hWpos.le), hB₂,
    fun h => (hunit t ht h).trans
    ((le_max_right 1 U).trans (hQsU.trans (le_mul_of_one_le_left hQsp.le hPK))), hsuccess, fun l j
    => (val l j).toReal, fun l j hj => (hUval l j hj).1, fun l j hj => (hUval l j hj).2⟩
  have hcut : B.cut K = i₀ + ℓ := by
    change i₀ + ((K * (ℓ / K) : ℕ) : ℤ) = i₀ + ℓ
    have hKdvd : K ∣ ℓ := (dvd_mul_left K (2 ^ 8)).trans hdiv
    rw [mul_comm, Nat.div_mul_cancel hKdvd]
  have hlarge : H + 2 * D + 4 * η < M := by dsimp only [M]; linarith only [hη₁]
  dsimp only
  have hchoice : channelChoice μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K
      (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
      (scaleW μ r t) (4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t)
      f b ω ω' = T.choice := T.runs_choice_eq.symm
  simp only [hchoice]
  refine ⟨R.runs_valid, ?_⟩
  intro u v p hp hvis hcost
  have hp' : IsLayeredWalk B.L (B.cut 0) (B.cut K) p := by
    rw [B.tubes_start_cut, hcut]
    exact hp
  have hv := R.runs_exists_mark p hp' hη₁ (by dsimp only [M]; linarith only [hD]) hvis hcost
  have hM' : D + η ≤ M := by dsimp only [M]; linarith only [hH₀, hD, hη₁]
  obtain ⟨run, hbefore, hafter⟩ := R.runs_single p hp' hη₁
    (by change 3 * η ≤ δ₀ / 20; linarith only [hηδ]) hM.le hηm hlarge hM' hcost hv
  obtain ⟨htime₁, htime₂, hclose, hlow⟩ := R.runs_read_single p hp' run hbefore hafter (ε := ε) (ξ
  := ξ) hH₀ hη₁ (by linarith only [hηε, hε]) hηmotion (by dsimp only [ξ]; linarith only
    [hηε, hε', hδ₀']) (by dsimp only [ξ]; linarith only [hηε, hε]) hlarge hcost
  exact ⟨htime₁, htime₂, run.curve, hclose, hlow⟩

/-- The selected candidates are a valid choice, and every competing layered walk visiting
their boxes obeys (b), including closeness at every vertex (AUD-P3 P15). -/
theorem channelChoice_forces_of_inputs
    (h_channel_units : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ K : ℕ, (∃ a : ℕ, K = 2 ^ a) → ∀ b : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k
      →
        ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
        ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
          2 ^ b * K ∣ ℓ ∧
          ((shortLen (k ^ 19) ℓ K : ℕ) : ℝ) * K = α * r ∧
          scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ C * (K : ℝ) ^ (-ρ) ∧
          Real.sqrt (α * K) ≤ K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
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
            -S + b l - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t :=
  channelChoice_forces_of_inputs_core h_channel_units h_scaleR_growth h_tubeMin_target F hU P hP μ
    hμ h₀ hh₀ hh₀' D δ₀ H ε hD hδ₀ hδ₀' hH hε hε' c₁ A A₂ D₁ hc₁ hA hA₂ hD₁

end FPPCurvature
