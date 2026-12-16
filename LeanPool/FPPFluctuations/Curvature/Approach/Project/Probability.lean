/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Project.ProbabilityAdapter
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Attainment
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Scales
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The exterior-conditioned bound for a crossing failure (pl:4199–4203). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The probability of a crossing failure given the exterior is small for small slack.
The cylinder tightness estimate is the input from CK-CYL. -/
theorem condOutside_crossingFail_le_of_useful_of_inputs
    (h_cylinderTight_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (T₀ : ℕ) (_hT₀ : 4 ≤ T₀) (τ D : ℝ)
    (hτ : 0 < τ) (_hτ' : τ < 1 / 4) (hD : 10 * ((T₀ : ℝ) + 2) < D) :
    ∀ M₀ : ℝ, 0 < M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (κ y : ℤ) (ω : Config 1), i₀ + 3 * (T₀ + 2) * 2 ^ j ≤ κ → κ + 3 * (T₀ + 2) * 2 ^ j ≤ i₁ →
      (∀ J, ∀ᵐ ξ' ∂Measure.infinitePi (fun _ : Edge 1 => F),
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
            (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y) ω ξ') ≠ ⊥) →
      condOutside (fun _ : Edge 1 => F) (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D κ y)
        (crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ κ y) ω ≤
        ENNReal.ofReal ξ := by
  obtain ⟨Γ, C, H₀, _hΓ, hC, hH₀, k₁, htight⟩ := h_cylinderTight_of_useful F hU P hP μ hμ
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  intro M₀ hM₀ ξ hξ
  let T : ℕ := T₀ + 2
  let K : ℝ := 2 * T
  have hK : 1 ≤ K := by
    have h := Nat.cast_nonneg (α := ℝ) T₀
    simp only [K, T, Nat.cast_add, Nat.cast_ofNat]
    linarith only [h]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hDpos : 0 < D := (by positivity : 0 < 10 * ((T₀ : ℝ) + 2)).trans hD
  let H := H₀ + 1 + 2 * C / ξ + D / c ^ 2 + M₀ / c + K + 2 * K / τ + 5 * K / τ
  have hH : 0 < H := by dsimp [H]; positivity
  have hp₁ : 0 ≤ 2 * C / ξ := by positivity
  have hp₂ : 0 ≤ D / c ^ 2 := by positivity
  have hp₃ : 0 ≤ M₀ / c := by positivity
  have hp₄ : 0 ≤ 2 * K / τ := by positivity
  have hp₅ : 0 ≤ 5 * K / τ := by positivity
  have hH₁ : H₀ ≤ H := by dsimp only [H]; linarith only [hp₁, hp₂, hp₃, hp₄, hp₅, hK]
  have hHξ : 2 * C / ξ ≤ H := by dsimp only [H]; linarith only [hH₀, hp₂, hp₃, hp₄, hp₅, hK]
  have hHD : D / c ^ 2 ≤ H := by dsimp only [H]; linarith only [hH₀, hp₁, hp₃, hp₄, hp₅, hK]
  have hHM : M₀ / c ≤ H := by dsimp only [H]; linarith only [hH₀, hp₁, hp₂, hp₄, hp₅, hK]
  have hHK : K ≤ H := by dsimp only [H]; linarith only [hH₀, hp₁, hp₂, hp₃, hp₄, hp₅]
  have hHτ₂ : 2 * K / τ ≤ H := by dsimp only [H]; linarith only [hH₀, hp₁, hp₂, hp₃, hp₅, hK]
  have hHτ₅ : 5 * K / τ ≤ H := by dsimp only [H]; linarith only [hH₀, hp₁, hp₂, hp₃, hp₄, hK]
  let v := H ^ (-Γ)
  have hv : 0 < v := Real.rpow_pos_of_pos hH _
  let σ₀ := min 1 (c * v / 2)
  refine ⟨σ₀, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro σ _hσ hσ₀
  let ρ₁ := ⌈H ^ Γ⌉₊
  obtain ⟨k₂, hscale⟩ := renew_eventually_scale_separation μ c 1 lam₁ lam₂ 1 hc hlam₂
    zero_lt_one T₀ ρ₁ hg
  refine ⟨max 2 (max k₁ k₂), ?_⟩
  intro k hk t ht i₀ i₁ _hi hspan f g j hr₀ hr₁ κ y ω hleft hright hfin
  let L : ℕ := k ^ 19
  let ρ : ℕ := 2 ^ j
  let m : ℕ := 2 * T * ρ
  let r : ℝ := ρ * L
  let s : ℝ := m * L
  let a : ℤ := κ - (T : ℤ) * ρ
  let b : ℤ := κ + (T : ℤ) * ρ
  let z : ℝ := y - t * ((κ * L : ℤ) : ℝ)
  let S := resampleCylinderEdges μ t L ρ T D κ y
  let D' : ℝ := D * scaleW μ r t / scaleW μ s t
  let φ (J : Fin 2) := projectCylinderPrice μ t L ρ T κ i₀ i₁ (f J) (g J) ω
  simp only [max_le_iff] at hk
  obtain ⟨hk, hk₁, hk₂⟩ := hk
  obtain ⟨_, hρ, hρ₁, _, _, _, _, _⟩ := hscale k hk₂ t ht ρ hr₀ hr₁
  have hL : 2 ≤ L := by
    exact hk.trans (Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hT : 0 < (T : ℤ) := by dsimp [T]; positivity
  have hρ' : 0 < (ρ : ℤ) := by exact_mod_cast (show 0 < ρ by omega)
  have hprod := mul_pos hT hρ'
  have hm : 0 < m := by dsimp [m, T, ρ]; positivity
  have hm₁ : H ^ Γ ≤ m := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast hρ₁.trans (show ρ ≤ m from Nat.le_mul_of_pos_left ρ (by dsimp [T]; positivity))
  change i₀ + 3 * (T : ℤ) * ρ ≤ κ at hleft
  change κ + 3 * (T : ℤ) * ρ ≤ i₁ at hright
  have ha : i₀ < a := by dsimp [a]; linarith only [hleft, hprod]
  have hb : b < i₁ := by dsimp [b]; linarith only [hright, hprod]
  have hab : a + (m : ℤ) = b := by dsimp [a, b, m]; ring
  have hms : (m : ℤ) ≤ i₁ - i₀ := by omega
  have hspan' : s ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
    have hh : ((m * L : ℕ) : ℝ) ≤ (((i₁ - i₀) * L : ℤ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_right hms (Int.natCast_nonneg L)
    rw [Nat.cast_mul] at hh
    exact (hh.trans hspan).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hr : 1 ≤ r := by
    rw [show r = ((ρ * L : ℕ) : ℝ) from (Nat.cast_mul _ _).symm]
    exact_mod_cast (show 1 ≤ ρ * L from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hs : s = K * r := by simp only [s, m, K, r, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hrs : r ≤ s := by rw [hs]; exact le_mul_of_one_le_left (zero_le_one.trans hr) hK
  have hratio : s / r = K := by rw [hs, mul_div_cancel_right₀ _ (by positivity : r ≠ 0)]
  have hqr : 0 < scaleR μ r t := (mul_pos hc (Real.rpow_pos_of_pos (by positivity : 0 < r)
    _)).trans_le (hg t ht r r hr le_rfl).2.2
  have ⟨hql, hqu, _⟩ := hg t ht r s hr hrs
  rw [hratio] at hql hqu
  have hq : c * scaleR μ r t ≤ scaleR μ s t :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le
      (Real.one_le_rpow hK (by norm_num))) hqr.le).trans hql
  have hqs : 0 < scaleR μ s t := (mul_pos hc hqr).trans_le hq
  have hwl : c ^ 2 * scaleW μ r t ≤ scaleW μ s t := by
    simpa only [scaleW, mul_pow] using pow_le_pow_left₀ (mul_nonneg hc.le hqr.le) hq 2
  have hwu : scaleW μ s t ≤ K * scaleW μ r t := by
    simpa only [scaleW, mul_pow, Real.sq_sqrt hKpos.le] using pow_le_pow_left₀ hqs.le hqu 2
  have hw : 0 ≤ scaleW μ r t := sq_nonneg _
  have hws : 0 < scaleW μ s t := pow_pos hqs 2
  have hW₁ : (D - 1) * scaleW μ r t ≤ H * scaleW μ s t := calc
    _ ≤ D * scaleW μ r t := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hw
    _ ≤ (H * c ^ 2) * scaleW μ r t := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos hc)).mp hHD) hw
    _ ≤ H * scaleW μ s t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hwl hH.le
  have hW₂ : scaleW μ s t / H ≤ scaleW μ r t :=
    (div_le_iff₀ hH).mpr (hwu.trans (mul_le_mul_of_nonneg_right hHK hw) |>.trans_eq (mul_comm ..))
  have hW₃ : scaleW μ s t / H ≤ τ * scaleW μ r t / 2 := by
    apply (div_le_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp hHτ₂) hw
    nlinarith only [h, hwu]
  have hQ₁ : M₀ * scaleR μ r t ≤ H * scaleR μ s t := calc
    _ ≤ (H * c) * scaleR μ r t := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hHM) hqr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hH.le
  have hQ₂ : 2 * σ * scaleR μ r t ≤ v * scaleR μ s t := by
    have h := mul_le_mul_of_nonneg_right (hσ₀.trans (min_le_right 1 _)) hqr.le
    have h' := mul_le_mul_of_nonneg_left hq hv.le
    nlinarith only [h, h']
  have hmargin : s / H ≤ r := by
    apply (div_le_iff₀ hH).mpr
    rw [hs, mul_comm r H]
    exact mul_le_mul_of_nonneg_right hHK (zero_le_one.trans hr)
  have hinterval : s / H ≤ τ * r / 5 := by
    apply (div_le_iff₀ hH).mpr
    rw [hs]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp hHτ₅) (zero_le_one.trans hr)
    nlinarith only [h]
  have hφ (J : Fin 2) (u w : ℤ) : φ J u w ≠ ⊤ ∧ φ J u w ≠ ⊥ := by
    obtain ⟨η, hη⟩ := (hfin J).exists
    exact project_cylinderPrice_finite ω η (f J) (g J) hL ha hb hm hη u w
  let bad (J : Fin 2) : Set (Config 1) :=
    {η | ¬ CylinderTight μ t L m a z (D' : EReal) (φ J) H v η}
  have hbad (J : Fin 2) : P (bad J) ≤ ENNReal.ofReal (C / H) :=
    htight H hH₁ k hk₁ m hm₁ (by simpa only [Nat.cast_mul] using hspan') v hv.le le_rfl t ht a z
      D' (φ J) (fun u w => (hφ J u w).2)
      (Eventually.of_forall fun η havail => project_cylinderValue_attained μ t L m a z D' (φ J) η
      havail)
  change Measure.infinitePi (fun _ : Edge 1 => F)
    {η | refill S ω η ∈ crossingFailSet μ t L i₀ i₁ f g ρ T T₀ D σ M₀ τ κ y} ≤ _
  rw [← Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  calc
    _ ≤ P (bad 0 ∪ bad 1) := by
      apply measure_mono
      intro η hη
      obtain ⟨J, hJ⟩ := project_not_cylinderTight_of_crossingFail ω η f g H v σ M₀ τ
        hws hw hW₁ hW₂ hW₃ hQ₁ hQ₂ hmargin hinterval hφ hη
      fin_cases J
      · exact Or.inl hJ
      · exact Or.inr hJ
    _ ≤ P (bad 0) + P (bad 1) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C / H) + ENNReal.ofReal (C / H) := add_le_add (hbad 0) (hbad 1)
    _ ≤ ENNReal.ofReal ξ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := (div_le_iff₀ hξ).mp hHξ
      rw [← add_div]
      exact (div_le_iff₀ hH).mpr (by linarith only [hh, mul_comm H ξ])

end FPPCurvature
