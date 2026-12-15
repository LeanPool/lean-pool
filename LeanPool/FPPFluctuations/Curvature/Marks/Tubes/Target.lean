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
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Rule
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Completion
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CM-TUBES, the deviation of the tube minimum from its target line. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter
open scoped NNReal

/-- CM-TUBES (v:diff, v:S, v:target; pl:4503–4528), conditional on CM-UNITS and CD-SWAP. -/
theorem tubeMin_target_of_inputs
    (h_channel_units : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
      ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ K : ℕ, (∃ a : ℕ, K = 2 ^ a) → ∀ b : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤
        k →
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (D δ₀ : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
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
            |u - σ * j / K| ≤ 3 * B₂ * scaleR μ (shortLen (k ^ 19) ℓ K) t := by
  obtain ⟨C, ρ, hC, hρ, hunits⟩ := h_channel_units F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨c, hc, hgrow⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨M, _hM, htangent⟩ := TubeSetup.tubes_tangent_unit_bound μ
  have hD₀ : 0 ≤ D := by linarith only [hD]
  obtain ⟨K₀, hK₀⟩ := tubes_scale_threshold hC hρ hD₀ (zero_le_one.trans hD₁) hδ₀ hA
  have hgrowthK : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨kM, hkM⟩ := eventually_atTop.mp (hgrowthK.eventually_ge_atTop (max 1 M / c))
  refine ⟨10, by norm_num, K₀, ?_⟩
  intro K hK dyadic H₁ B₁ B₂ hH₁ hB₁ hB₂ _hB₂max
  let PK := Real.log K ^ A
  obtain ⟨hKpos, hPK, hKD, hsmall⟩ := hK₀ K hK
  have hKpos' : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hKone : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hH₁' : 10 * PK ≤ H₁ := hH₁
  have hB : 1 ≤ B₁ := by linarith only [hPK, hH₁', hB₁]
  obtain ⟨ku, hku⟩ := hunits K dyadic 8
  refine ⟨max 8 (max kM ku), ?_⟩
  intro k hk t ht r hr α hα i₀ ℓ hℓ _hdiv y₀ ω ω' hsuccess f b hf hfLip hb j hj
  let L := k ^ 19
  let s := shortLen L ℓ K
  let Q := scaleR μ r t
  let Qs := scaleR μ s t
  let w := scaleW μ s t
  let W := scaleW μ r t
  obtain ⟨_, hsK, hrat, hrat'⟩ := hku k ((le_max_right kM ku).trans ((le_max_right 8 _).trans hk))
    t ht r hr α hα ℓ hℓ
  have hk8 : 8 ≤ k := (le_max_left 8 _).trans hk
  have hkL : k ≤ L := by
    calc
      k = k ^ (1 : ℕ) := (pow_one k).symm
      _ ≤ L := pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : 1 ≤ 19)
  obtain ⟨a, _, her, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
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
  have hQsM : max 1 M ≤ Qs := calc
    _ ≤ c * (k : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp (hkM k ((le_max_left kM ku).trans ((le_max_right 8 _).trans hk)))
    _ ≤ c * (s : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hks) (by
        norm_num)) hc.le
    _ ≤ _ := (hgrow t ht s s hs1 le_rfl).2.2
  have hQs1 : 1 ≤ Qs := (le_max_left 1 M).trans hQsM
  have hQsp : 0 < Qs := zero_lt_one.trans_le hQs1
  have hQp : 0 < Q := (mul_pos hc (Real.rpow_pos_of_pos hrp _)).trans_le
    (hgrow t ht s r hs1 hsr).2.2
  have hQm (m : ℕ) (hm : 1 ≤ m) (_hmK : m ≤ K) :
      0 ≤ scaleR μ (m * (s : ℝ)) t ∧ scaleR μ (m * (s : ℝ)) t ≤ Real.sqrt m * Qs := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsle : (s : ℝ) ≤ m * s := le_mul_of_one_le_left (Nat.cast_nonneg _) hm'
    obtain ⟨_, hi, hlo⟩ := hgrow t ht s (m * (s : ℝ)) hs1 hsle
    rw [mul_div_cancel_right₀ _ (show (s : ℝ) ≠ 0 by positivity)] at hi
    exact ⟨(mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans hlo, hi⟩
  obtain ⟨hwlo, hwhi, hwbox, hwconn⟩ := tubes_width_bounds hKpos' hαp hQp hQsp hrat hrat' hD₀
    hδ₀'.le hPK hsmall
  have hw1 : 1 ≤ w := by change 1 ≤ Qs ^ 2; nlinarith only [hQs1]
  have hWpos : 0 < W := by change 0 < Q ^ 2; positivity
  have hratio : D * Q / K ≤ B₁ * Qs := by
    rw [show (K : ℝ) / 2 = 1 / 2 * K by ring] at hKD
    have h := hKD.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hαhalf hKpos'.le)).trans
      hrat')
    have h' : D * Q ≤ K * Qs := (le_div_iff₀ hQp).mp h
    have h'' : D * Q / K ≤ Qs := (div_le_iff₀ hKpos').mpr (by simpa only [mul_comm Qs] using h')
    exact h''.trans (le_mul_of_one_le_left hQsp.le hB)
  have hb' : |b * Q / K| ≤ B₁ * Qs := by
    rw [abs_div, abs_mul, abs_of_pos hQp, abs_of_pos hKpos']
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hQp.le) hKpos'.le).trans hratio
  let T : TubeSetup := ⟨μ, t, r, α, δ₀, L, i₀, ℓ, y₀, K, D, c₁, PK, w, D₁ * w, Qs,
    H₁, B₁, B₂, fun m => scaleR μ (m * (s : ℝ)) t, f, ω, ω'⟩
  have hfit : T.Fits := by
    refine ⟨by change 1 ≤ L; omega, hKpos, hαp, hrp, hsK, hk8.trans hks, hδ₀'.le, hD₀, hw1,
      hWpos, hwhi, hwlo, ?_, ?_, hwconn, hf, hfLip⟩
    · change 1 / 2 ≤ D₁ * w
      exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le hD₁ hw1)
    · change D₁ * w + (D + 1 / 2) * w ≤ δ₀ / 10 * W
      rw [← add_mul, ← add_assoc]
      exact hwbox
  have hUnit {x y : Vertex 1} (hxy : (latticeGraph 1).Adj x y) :
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs :=
    (htangent t ht hxy).trans ((le_max_right 1 M).trans (hQsM.trans (le_mul_of_one_le_left hQsp.le
      hPK)))
  let σ := (-(4 * B₁ * K * Qs / Q) + b) * Q
  have heq : -σ / K = 4 * B₁ * Qs - b * Q / K := by
    dsimp only [σ]
    field_simp [hKpos'.ne', hQp.ne']
    ring
  have hslo : 3 * B₁ * Qs ≤ -σ / K := by
    rw [heq]
    linarith only [(abs_le.mp hb').2]
  have hshi : -σ / K ≤ 5 * B₁ * Qs := by
    rw [heq]
    linarith only [(abs_le.mp hb').1]
  obtain ⟨u, hu, herr⟩ := TubeSetup.tubes_rule_target hfit (show 2 ≤ L by omega)
    hsuccess hc₁.le (zero_le_one.trans hPK) hQsp.le hQm hUnit hH₁ hB₁ hB₂ σ hslo hshi j hj
  refine ⟨u, ?_, herr⟩
  rw [TubeSetup.value, TubeSetup.field, TubeSetup.tubes_rule_choices] at hu
  exact hu

end FPPCurvature
