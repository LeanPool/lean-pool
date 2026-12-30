/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.RegSoft.Average
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive
import LeanPool.FPPFluctuations.Lattice.RegSoft.Comparison
import LeanPool.FPPFluctuations.Lattice.RegSoft.Connection
import LeanPool.FPPFluctuations.Lattice.RegSoft.Deficit
import LeanPool.FPPFluctuations.Lattice.RegSoft.Moments
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.RegFlat
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.RegLow.Direct
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-!
# The positive soft mean and the deficit bound

Prepend a strip of relative length δ. With high probability its nearest
initial site connects to every candidate soft minimizer in the prescribed
window. The resulting comparison uses the positive flat mean at the longer
length (regularity.tex, lines 356–372).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_soft_normalized_flat (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) {q Q C c : ℝ} (hq : 0 < q)
    (hQ : q ≤ Q) (hQ₂ : Q ≤ 2 * q) (hc : 0 < c) (hC : 0 < C)
    (hint : Integrable (fun ω => |(regFlat μ t b a a' x ω).toReal| ^ 4) P)
    (hm : c * Q ≤ (∫ ω, (regFlat μ t b a a' x ω).toReal ∂P))
    (h₄ : (∫ ω, |(regFlat μ t b a a' x ω).toReal| ^ 4 ∂P) ≤ C * Q ^ 4) :
    let X := fun ω => q⁻¹ * (regFlat μ t b a a' x ω).toReal
    c ≤ (∫ ω, X ω ∂P) ∧ Integrable (fun ω => X ω ^ 2) P ∧
      (∫ ω, X ω ^ 2 ∂P) ≤ 16 * C + 1 := by
  intro X
  have hmX : Measurable X := (regFlat_measurable μ t b a a' x).ereal_toReal.const_mul _
  have hx (ω : Config 1) : |X ω| ^ 4 = q⁻¹ ^ 4 *
      |(regFlat μ t b a a' x ω).toReal| ^ 4 := by
    simp only [X, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le), mul_pow]
  have hi : Integrable (fun ω => |X ω| ^ 4) P := by
    simp_rw [hx]
    exact hint.const_mul _
  obtain ⟨hi₂, hs⟩ := reg_soft_sq_of_fourth hmX hi
  refine ⟨?_, hi₂, hs.trans ?_⟩
  · have hh := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hQ hc.le).trans hm) (inv_nonneg.mpr hq.le)
    change c ≤ ∫ ω, q⁻¹ * (regFlat μ t b a a' x ω).toReal ∂P
    rw [integral_const_mul]
    rw [mul_comm c q, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at hh
    exact hh
  · have hrat : 0 ≤ q⁻¹ * Q := mul_nonneg (inv_nonneg.mpr hq.le) (hq.le.trans hQ)
    have hrat₂ : q⁻¹ * Q ≤ 2 := by
      rw [mul_comm q⁻¹, ← div_eq_mul_inv]
      exact (div_le_iff₀ hq).mpr hQ₂
    simp_rw [hx, integral_const_mul]
    have h := mul_le_mul_of_nonneg_left h₄ (pow_nonneg (inv_nonneg.mpr hq.le) 4)
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrat hrat₂ 4) hC.le
    rw [mul_pow] at ht
    norm_num only [show (2 : ℝ) ^ 4 = 16 by norm_num] at ht
    linarith only [h, ht]

private theorem reg_soft_eventually_prepend (δ θ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hθ : 0 < θ)
    (R : ℕ) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      let r := ⌊δ * (s : ℝ)⌋₊
      R ≤ r ∧ 2 ≤ r ∧ r ≤ s ∧ δ * (s : ℝ) ≤ 2 * r ∧ (r : ℝ) ≤ δ * s ∧
        δ * (s : ℝ) - r ≤ θ * δ * s := by
  obtain ⟨S, hS⟩ := exists_nat_ge (max ((max R 2 : ℕ) : ℝ) (max 2 (1 / θ)) / δ)
  refine ⟨S, ?_⟩
  intro s hs r
  have hsR : (S : ℝ) ≤ s := by exact_mod_cast hs
  have hbig := (div_le_iff₀ hδ).mp (hS.trans hsR)
  rw [mul_comm (s : ℝ)] at hbig
  have hr : max R 2 ≤ r := Nat.le_floor ((le_max_left _ _).trans hbig)
  have hlo : (2 : ℝ) ≤ δ * s := (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  have hθlo : 1 ≤ θ * (δ * s) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hbig))
  have hs₀ : 0 ≤ δ * (s : ℝ) := by positivity
  have hhi : (r : ℝ) ≤ δ * s := Nat.floor_le hs₀
  have hnext : δ * (s : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrs : (r : ℝ) ≤ s := hhi.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ₁)
  exact ⟨(le_max_left _ _).trans hr, (le_max_right _ _).trans hr, by exact_mod_cast hrs,
    by linarith only [hlo, hnext], hhi, by linarith only [hθlo, hnext]⟩

private theorem reg_soft_connection_budget {m Cc p : ℝ} (hm : 0 < m) (hCc : 0 < Cc)
    (hp : 0 < p) : ∃ v δ V : ℝ, 1 ≤ v ∧ Cc * Real.exp (-v) ≤ p ∧
      0 < δ ∧ δ ≤ 1 ∧ V = Cc * δ ^ (1 / 10 : ℝ) * v ^ 2 ∧ V ≤ m / 8 := by
  let v := max 1 (Real.log (Cc / p))
  have hv : 1 ≤ v := le_max_left _ _
  have hvp : Cc * Real.exp (-v) ≤ p := by
    have hh := Real.exp_le_exp.mpr (neg_le_neg (le_max_right 1 (Real.log (Cc / p))))
    rw [Real.exp_neg (Real.log (Cc / p)), Real.exp_log (div_pos hCc hp)] at hh
    calc
      _ ≤ Cc * (Cc / p)⁻¹ := mul_le_mul_of_nonneg_left hh hCc.le
      _ = p := by field_simp
  let ρ := min 1 (m / (8 * (Cc * v ^ 2)))
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos hm (by positivity))
  let δ := ρ ^ (10 : ℕ)
  have hδ : 0 < δ := pow_pos hρ _
  have hδ₁ : δ ≤ 1 := pow_le_one₀ hρ.le (min_le_left _ _)
  let V := Cc * δ ^ (1 / 10 : ℝ) * v ^ 2
  have hV : V ≤ m / 8 := by
    have heq : δ ^ (1 / 10 : ℝ) = ρ := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    have hh := (le_div_iff₀ (show 0 < 8 * (Cc * v ^ 2) by positivity)).mp
      (show ρ ≤ m / (8 * (Cc * v ^ 2)) from min_le_right _ _)
    dsimp only [V]
    rw [heq]
    nlinarith only [hh]
  exact ⟨v, δ, V, hv, hvp, hδ, hδ₁, rfl, hV⟩

private theorem reg_soft_prepend_geometry {a a' : ℤ} {r s : ℕ} (hdist : |a' - a| = s) :
    let aₚ := if a ≤ a' then a - (r : ℤ) else a + (r : ℤ)
    ((aₚ ≤ a ∧ a ≤ a') ∨ (a' ≤ a ∧ a ≤ aₚ)) ∧ |a - aₚ| = r ∧
      |a' - aₚ| = (s + r : ℕ) := by
  intro aₚ
  have hor : (aₚ ≤ a ∧ a ≤ a') ∨ (a' ≤ a ∧ a ≤ aₚ) := by
    by_cases hab : a ≤ a'
    · exact Or.inl ⟨by dsimp [aₚ]; rw [ite_eq_left hab]; omega, hab⟩
    · exact Or.inr ⟨le_of_not_ge hab, by dsimp [aₚ]; rw [ite_eq_right hab]; omega⟩
  have hpdist : |a - aₚ| = r := by
    by_cases hab : a ≤ a'
    · simp [aₚ, ite_eq_left hab]
    · simp [aₚ, ite_eq_right hab]
  have hlong : |a' - aₚ| = (s + r : ℕ) := by
    rcases hor with ⟨hl, hh⟩ | ⟨hh, hl⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hdist
      rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hpdist
      rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans hh))]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hdist
      rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hpdist
      rw [abs_of_nonpos (sub_nonpos.mpr (hh.trans hl))]
      omega
  exact ⟨hor, hpdist, hlong⟩

private theorem reg_soft_connection_bad (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {t b h W C : ℝ} {a a' : ℤ} {r : ℕ} (hr₂ : 2 ≤ r)
    {mass : ℝ≥0∞}
    (hforward : ∀ (l y : ℤ) (i : ℝ), |regOffset t i l y| ≤ 1 / 2 →
      P {ω | ∃ z : ℤ, |regOffset t i (l + r) z| ≤ W ∧
        C < (regStripCost μ t b l (l + r) y z ω).toReal} ≤ mass) :
    let aₚ := if a ≤ a' then a - (r : ℤ) else a + (r : ℤ)
    let xₚ := round (t * (aₚ : ℝ) + h)
    let Bad := {ω | ∃ x : ℤ, |regOffset t h a x| ≤ W ∧
      C < (regStripCost μ t b aₚ a xₚ x ω).toReal}
    P Bad ≤ mass := by
  intro aₚ xₚ Bad
  have hBad : P Bad ≤ mass := by
    by_cases hab : a ≤ a'
    · have heq : aₚ + (r : ℤ) = a := by dsimp [aₚ]; rw [ite_eq_left hab]; omega
      simpa only [Bad, heq] using hforward aₚ xₚ h (reg_soft_round_offset t h aₚ)
    · have heq : -aₚ + (r : ℤ) = -a := by dsimp [aₚ]; rw [ite_eq_right hab]; omega
      have hr₂Z : 2 ≤ (r : ℤ) := by exact_mod_cast hr₂
      have ha' : -aₚ < -a := by omega
      have hw' : 2 ≤ -a - -aₚ := by omega
      have hy : |regOffset t (-h) (-aₚ) (-xₚ)| ≤ 1 / 2 := by
        rw [show regOffset t (-h) (-aₚ) (-xₚ) = -regOffset t h aₚ xₚ by
          simp only [regOffset, Int.cast_neg]; ring, abs_neg]
        exact reg_soft_round_offset t h aₚ
      have hh' := hforward (-aₚ) (-xₚ) (-h) hy
      rw [heq] at hh'
      have hrefl := reg_soft_strip_window_measure_neg F P hP μ t b (-h) W C
        ha' hw' (-xₚ)
      simp only [neg_neg] at hrefl
      exact hrefl.trans_le hh'
  exact hBad

private theorem reg_soft_mean_subtract_errors {m T D g x₂ g₂ prob : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hD : 0 < D) (hX₂ : x₂ ≤ T) (hG₂ : g₂ ≤ D) :
    let η := m / (8 * (T + D + 1))
    let p := m * η / 32
    prob ≤ p + p + p →
    m ≤ g + m / 4 + η * (x₂ + g₂) + η⁻¹ * prob → m / 2 ≤ g := by
  intro η p hprob hcomp
  have hη : 0 < η := by dsimp [η]; positivity
  have hηerr : η * (T + D) ≤ m / 8 := by
    have heq : η * (T + D + 1) = m / 8 := by dsimp [η]; field_simp
    linarith only [heq, hη]
  have hperr : η⁻¹ * (p + p + p) = 3 * m / 32 := by
    dsimp [p]
    field_simp
    norm_num
  have hmeanG : m / 2 ≤ g := by
    have h₁ := (mul_le_mul_of_nonneg_left (add_le_add hX₂ hG₂) hη.le).trans hηerr
    have h₂ := (mul_le_mul_of_nonneg_left hprob (inv_nonneg.mpr hη.le)).trans_eq hperr
    linarith only [hcomp, h₁, h₂, hm]
  exact hmeanG

private theorem reg_soft_near_of_penalty {L k q a₀ M x : ℝ} (hL : 0 < L)
    (hk : 0 < k) (hq : 0 < q) (hx₀ : 0 ≤ x) (hf : L / k ≤ M - 2 * a₀)
    (hx : (M - 2 * a₀) * x / q ^ 2 ≤ L) : x ≤ k * q ^ 2 := by
  have hnon := div_nonneg hx₀ (sq_nonneg q)
  have hh : (L / k) * x / q ^ 2 ≤ L := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right hf hnon).trans
      ((mul_div_assoc _ _ _).symm.le.trans hx)
  have hh' := (div_le_iff₀ (sq_pos_of_pos hq)).mp hh
  have hLk : 0 < L / k := div_pos hL hk
  apply le_of_mul_le_mul_left _ hLk
  calc
    _ ≤ L * q ^ 2 := hh'
    _ = _ := by field_simp

private theorem reg_soft_window_width {g M s q : ℝ} (hg : 0 < g)
    (hN : max 1 (M / g ^ 2) ≤ s ^ (1 / 4 : ℝ)) (hqgrow : g * s ^ (1 / 4 : ℝ) ≤ q) :
    M / 2 ≤ q ^ 2 := by
  have hMwidth : M / 2 ≤ q ^ 2 := by
    have h₁ := (le_max_left _ _).trans hN
    have h₂ := (le_max_right _ _).trans hN
    have h₃ := (div_le_iff₀ (sq_pos_of_pos hg)).mp h₂
    have h₄ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ s ^ (1 / 4 : ℝ) * g ^ 2 by positivity)
    have h₅ := pow_le_pow_left₀ (by positivity :
      0 ≤ g * s ^ (1 / 4 : ℝ)) hqgrow 2
    nlinarith only [h₃, h₄, h₅]
  exact hMwidth

/-- The statement assumed as `h_reg_measure_low_le_of_atom_lt_half` in
`reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`. -/
private abbrev RegMeasureLowLeOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        (∀ k : ℕ, 1 ≤ k → k ≤ s →
          P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
          P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
        (∀ v : ℝ, 1 ≤ v →
          P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
          P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * v))))

/-- The statement assumed as `h_reg_flat_mean_fourth_of_atom_lt_half` in
`reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`. -/
private abbrev RegFlatMeanFourthOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          let X := fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal
          c * scaleR μ s t ≤ (∫ ω, X ω ∂P) ∧
          (∫ ω, |X ω| ^ 4 ∂P) ≤ C * scaleR μ s t ^ 4

/-- The statement assumed as `h_reg_tangent_connection_of_atom_lt_half` in
`reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`. -/
private abbrev RegTangentConnectionOfAtomLtHalfInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
          ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
            let q := scaleR μ m t
            P {ω | ∃ y : Vertex 1,
              |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
              |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
              C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
            ENNReal.ofReal (C * Real.exp (-v))

/-- The statement assumed as `h_int_scaleR_growth_and_isC1HolderOnCircle` in
`reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`. -/
private abbrev IntScaleRGrowthAndIsC1HolderOnCircleInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      IsC1HolderOnCircle μ (1 / 2) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`. -/
private abbrev RegSoftMeanAndDeficitOfAtomLtHalfOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) : Prop :=
    ∃ a₀ M c C : ℝ, 0 < a₀ ∧ M > 2 * a₀ + 1 ∧ 0 < c ∧ 0 < C ∧
      ∃ (N : ℕ) (_hN : 2 ≤ N),
      ∀ t : ℝ, |t| ≤ 1 → ∀ (s : ℕ) (_hs : N ≤ s), ∀ h : ℝ, ∀ a a' : ℤ, |a' - a| = s →
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        let hq : 0 < q := (Provider.scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
        let G := fun ω => (regSoft μ t b M h q hq a a' ω).toReal
        let Z := fun ω => (regDeficit μ t b a₀ h q hq a a' ω).toReal
        (∀ᵐ ω ∂P,
          ⊥ < regSoft μ t b M h q hq a a' ω ∧ regSoft μ t b M h q hq a a' ω < ⊤ ∧
          regDeficit μ t b a₀ h q hq a a' ω < ⊤ ∧ 0 ≤ Z ω ∧ -Z ω ≤ G ω) ∧
        Integrable G P ∧ Integrable (fun ω => (G ω) ^ 2) P ∧
        Integrable (fun ω => Real.exp (c * Z ω)) P ∧
        c ≤ (∫ ω, G ω ∂P) ∧ (∫ ω, (G ω) ^ 2 ∂P) ≤ C ∧
        (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C

/-- Lengthening a segment by at most its own length at most doubles the scale `scaleR`. -/
private theorem reg_soft_scaleR_add_le (μ : PtNorm 1) (t : ℝ) {s r : ℕ} (hs : 1 ≤ s) (hrs : r ≤ s)
    (hq : 0 ≤ scaleR μ s t) : scaleR μ (s + r : ℕ) t ≤ 2 * scaleR μ s t := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0 : ℝ) < s := zero_lt_one.trans_le hs₁
  have hlen : (s : ℝ) ≤ (s + r : ℕ) := by exact_mod_cast (show s ≤ s + r by omega)
  refine (scaleR_le_sqrt_mul μ hs₀ hlen t).trans
    (mul_le_mul_of_nonneg_right ?_ hq)
  apply Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hs₀).2 ?_⟩
  push_cast
  have hr' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  linarith only [hr', hs₁]

/-- The configurations for which some strip connection to a nearby point is expensive. -/
private theorem reg_soft_measurableSet_bad (μ : PtNorm 1) (t b h W c : ℝ) (a₀ a x₀ : ℤ) :
    MeasurableSet {ω : Config 1 | ∃ x : ℤ, |regOffset t h a x| ≤ W ∧
      c < (regStripCost μ t b a₀ a x₀ x ω).toReal} := by
  rw [show {ω : Config 1 | ∃ x : ℤ, |regOffset t h a x| ≤ W ∧
      c < (regStripCost μ t b a₀ a x₀ x ω).toReal} = ⋃ x : ℤ, {ω | |regOffset t h a x| ≤ W ∧
      c < (regStripCost μ t b a₀ a x₀ x ω).toReal} by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]]
  exact MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (regStripCost_measurable μ t b a₀ a x₀ x).ereal_toReal)

/-- The proof of `reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs`, stated with names for its
long hypotheses and its conclusion. -/
private theorem reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs_core
    (h_reg_measure_low_le_of_atom_lt_half : RegMeasureLowLeOfAtomLtHalfInput)
    (h_reg_flat_mean_fourth_of_atom_lt_half : RegFlatMeanFourthOfAtomLtHalfInput)
    (h_reg_tangent_connection_of_atom_lt_half : RegTangentConnectionOfAtomLtHalfInput)
    (h_int_scaleR_growth_and_isC1HolderOnCircle : IntScaleRGrowthAndIsC1HolderOnCircleInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    RegSoftMeanAndDeficitOfAtomLtHalfOfInputsConclusion P μ := by
  unfold RegSoftMeanAndDeficitOfAtomLtHalfOfInputsConclusion
  obtain ⟨c₁, c₂, CL, hc₁, hc₂, hCL, hlow⟩ :=
    h_reg_measure_low_le_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨a₀, A, d, B, ha₀, hA, hd, _, htail⟩ :=
    reg_measure_deficit_gt F P hP μ hc₁ hc₂ hCL
      (fun t ht s hs h => (hlow t ht s hs h).2)
  obtain ⟨cz, Dz, hcz, hDz, hmom⟩ := reg_soft_exp_moment P (B := B) hA hd
  obtain ⟨m, CF, hm, hCF, NF, hNF, hflat⟩ :=
    h_reg_flat_mean_fourth_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨θ, Cc, hθ, hθ₁, hCc, hconn⟩ :=
    h_reg_tangent_connection_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨hC1, g, hg, hgrowth⟩ :=
    h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ
  obtain ⟨_, K₀, _, hK₀, hrough⟩ := regLow_rough_scale μ
  let K := K₀ ^ 2
  have hK : 0 < K := sq_pos_of_pos hK₀
  obtain ⟨As, hAs, hstrip⟩ :=
    measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle F
      (assumptionW_of_atom_lt_half F hexp hatom) P hP μ hμ
      (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
      (by norm_num) (by norm_num) hC1 (3 + 2 * K) (by positivity)
  obtain ⟨Hs, hHs, hstrip₂⟩ := hstrip 2
  let J := (2 / cz ^ 2) * Dz
  let T := 16 * CF + 1
  let D := J + 2 * T + 2
  have hJ : 0 < J := by dsimp [J]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let η := m / (8 * (T + D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let p := m * η / 32
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨v, δ, V, hv, hvp, hδ, hδ₁, hVdef, hV⟩ := reg_soft_connection_budget hm hCc hp
  let k := θ / 2 * δ
  have hk : 0 < k := by dsimp [k]; positivity
  let L := (D + J + 2) / p
  have hL : 0 < L := by dsimp [L]; positivity
  let M := 2 * a₀ + 2 + L / k
  have hM : 2 * a₀ + 1 < M := by
    have := div_pos hL hk
    dsimp [M]
    linarith
  have hM₀ : 0 < M := by linarith only [hM, ha₀]
  obtain ⟨NC, _, hcfree⟩ := hconn δ hδ hδ₁
  obtain ⟨R, herr⟩ := reg_soft_connection_errors As Hs K g k (m / 8) p
    hAs hHs hK hg hk (by positivity) hp
  obtain ⟨NS, hsched⟩ := reg_soft_eventually_prepend δ θ hδ hδ₁ hθ R
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_ge_atTop (max 1 (M / g ^ 2)))
  obtain ⟨NM, hNM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hlarge)
  let N := max (max NF NC) (max NS NM)
  have hN : 2 ≤ N := by dsimp [N]; omega
  let c := min cz (m / 2)
  have hc : 0 < c := lt_min hcz (half_pos hm)
  refine ⟨a₀, M, c, max D Dz, ha₀, hM, hc, lt_max_of_lt_right hDz, N, hN, ?_⟩
  intro t ht s hs h a a' hdist b q hq G Z
  have hsF : NF ≤ s := by dsimp [N] at hs; omega
  have hsC : NC ≤ s := by dsimp [N] at hs; omega
  have hsS : NS ≤ s := by dsimp [N] at hs; omega
  have hsM : NM ≤ s := by dsimp [N] at hs; omega
  have hs₂ : 2 ≤ s := hN.trans hs
  have hs₁R : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hwidth : 2 ≤ |a' - a| := by rw [hdist]; exact_mod_cast hs₂
  let r := ⌊δ * (s : ℝ)⌋₊
  obtain ⟨hrR, hr₂, hrs, hrlo, hrhi, hrnear⟩ := hsched s hsS
  have hqgrow : g * (s : ℝ) ^ (1 / 4 : ℝ) ≤ q :=
    (hgrowth t ht 1 s le_rfl hs₁R).2.2
  have hW : q ^ 2 ≤ K * (s : ℝ) := by
    have hh := pow_le_pow_left₀ hq.le (hrough t ht s hs₁R).2 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact hh
  have hMwidth := reg_soft_window_width hg (hNM s hsM) hqgrow
  let aₚ := if a ≤ a' then a - (r : ℤ) else a + (r : ℤ)
  let xₚ := round (t * (aₚ : ℝ) + h)
  let x₀ := round (t * (a : ℝ) + h)
  obtain ⟨hor, hpdist, hlong⟩ := reg_soft_prepend_geometry (r := r) hdist
  have hwp : 2 ≤ |a - aₚ| := by rw [hpdist]; exact_mod_cast hr₂
  have hwl : 2 ≤ |a' - aₚ| := by rw [hlong]; exact_mod_cast (show 2 ≤ s + r by omega)
  have hb := reg_deriv_supporting_slope μ (regDouble_chart_differentiable μ hC1 t)
  obtain ⟨hiS, ζ, _, _, hζ⟩ :=
    regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP μ hμ t b
      (ht.trans (by norm_num)) hb a a' x₀ hwidth
  obtain ⟨hiL, _, _, _, hfiniteL⟩ :=
    regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP μ hμ t b
      (ht.trans (by norm_num)) hb aₚ a' xₚ hwl
  have ⟨hmeanS, hfourS⟩ := hflat t ht s hsF a a' x₀ hdist
  have ⟨hmeanL, hfourL⟩ := hflat t ht (s + r) (by omega) aₚ a' xₚ hlong
  let QS := scaleR μ (s + r : ℕ) t
  have hlen : (s : ℝ) ≤ (s + r : ℕ) := by exact_mod_cast (show s ≤ s + r by omega)
  have hsposR : (0 : ℝ) < s := zero_lt_one.trans_le hs₁R
  have hQQ : q ≤ QS := scaleR_mono μ hsposR hlen t
  have hQQ₂ : QS ≤ 2 * q := reg_soft_scaleR_add_le μ t (by omega) hrs hq.le
  let X₀ := fun ω => q⁻¹ * (regFlat μ t b a a' x₀ ω).toReal
  let X := fun ω => q⁻¹ * (regFlat μ t b aₚ a' xₚ ω).toReal
  obtain ⟨_, hiX₀, hX₀⟩ := reg_soft_normalized_flat P μ t b a a' x₀ hq le_rfl
    (by linarith only [hq]) hm hCF (hiS 4) hmeanS hfourS
  obtain ⟨hmean, hiX₂, hX₂⟩ :=
    reg_soft_normalized_flat P μ t b aₚ a' xₚ hq hQQ hQQ₂ hm hCF (hiL 4) hmeanL hfourL
  let Y := regDeficit μ t b a₀ h q hq a a'
  have hmZ : Measurable Z := (regDeficit_measurable μ t b a₀ h q hq a a').ereal_toReal
  have hmG : Measurable G := (regSoft_measurable μ t b M h q hq a a').ereal_toReal
  obtain ⟨hfinZ, hiexp, hexpm⟩ := hmom (Y := Y) (regDeficit_measurable μ t b a₀ h q hq a a')
    (regDeficit_nonneg μ t b a₀ h q hq a a') (htail t ht s hs₂ h a a' hdist)
  have hZa (ω : Config 1) : 0 ≤ Z ω := by
    have hh := regDeficit_nonneg μ t b a₀ h q hq a a' ω
    rcases eq_or_ne (Y ω) ⊤ with he | he
    · change 0 ≤ (Y ω).toReal
      rw [he, EReal.toReal_top]
    · exact EReal.toReal_le_toReal hh (by simp) he
  have hiZb := hiexp.const_mul (2 / cz ^ 2)
  have hiZ₂ : Integrable (fun ω => Z ω ^ 2) P :=
    hiZb.mono' (hmZ.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact reg_soft_sq_le_exp hcz (hZa ω))
  have hZ₂ : (∫ ω, Z ω ^ 2 ∂P) ≤ J := by
    refine (integral_mono hiZ₂ hiZb (fun ω => reg_soft_sq_le_exp hcz (hZa ω))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hexpm (by positivity)
  have hopt := hfinZ.mono fun ω hω => regSoft_attains_of_deficit_lt_top μ t b M a₀ h q hq
    hwidth ω ha₀ (by linarith only [hM]) hω
  have hbnd : ∀ᵐ ω ∂P, -Z ω ≤ G ω ∧ G ω ≤ X₀ ω + 1 := by
    filter_upwards [hopt, hζ] with ω ⟨hbot, _, _, hG, _⟩ ⟨_, _, hζ⟩
    refine ⟨hG, (reg_soft_le_flat μ t b M h q hq hwidth x₀ _ ω hbot hζ).trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left (reg_soft_round_offset t h a) hM₀.le
    have hpen : M * |regOffset t h a x₀| / q ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hq)).mpr (by linarith only [hh, hMwidth])
    exact add_le_add (le_refl (X₀ ω)) hpen
  obtain ⟨hiG₂, hG₂'⟩ := reg_soft_sq_of_bounds hmG hiX₀ hiZ₂ hbnd
  have hG₂ : (∫ ω, G ω ^ 2 ∂P) ≤ D := by dsimp [D]; linarith only [hG₂', hX₀, hZ₂]
  have hiG := reg_soft_integrable_of_sq hmG hiG₂
  have hiX := reg_soft_integrable_of_sq ((regFlat_measurable μ t b aₚ a' xₚ).ereal_toReal.const_mul
    _) hiX₂
  let W := k * q ^ 2
  let Bad := {ω | ∃ x : ℤ, |regOffset t h a x| ≤ W ∧
    (V + m / 8) * q < (regStripCost μ t b aₚ a xₚ x ω).toReal}
  let Far := {ω | L < G ω + Z ω}
  have hmBad : MeasurableSet Bad := reg_soft_measurableSet_bad μ t b h W _ aₚ a xₚ
  have hmFar : MeasurableSet Far := measurableSet_lt measurable_const (hmG.add hmZ)
  obtain ⟨hlog, hdecay, hwindow⟩ := herr s r hrR hr₂ hrs
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hqgrow (by positivity : 0 ≤ m / 8))
  have hwindow' : (1 / 2 : ℝ) ≤ k * q ^ 2 := hwindow.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqgrow 2) hk.le)
  have hforward (l y : ℤ) (i : ℝ) (hy : |regOffset t i l y| ≤ 1 / 2) :
      P {ω | ∃ z : ℤ, |regOffset t i (l + r) z| ≤ W ∧
        (V + m / 8) * q < (regStripCost μ t b l (l + r) y z ω).toReal} ≤
        ENNReal.ofReal (p + p) :=
    reg_soft_strip_window_measure_forward P μ t b l y i q θ δ V (m / 8) As Hs K p
      hθ hθ₁ hδ hr₂ ht hrlo hrhi hrnear hW hK hwindow' hy hAs hHs hlog' hdecay
      (by simpa only [hVdef] using
        (hcfree s hsC t ht (vtx l y) v hv).trans (ENNReal.ofReal_le_ofReal hvp))
      (hstrip₂ r hr₂)
  have hBad : P Bad ≤ ENNReal.ofReal (p + p) :=
    reg_soft_connection_bad F P hP μ (a := a) (a' := a') (h := h) hr₂ hforward
  have hBadR : P.real Bad ≤ p + p := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hFarR : P.real Far ≤ p := reg_soft_measure_sum_gt P hiG₂ hiZ₂ hp hG₂ hZ₂
  have hprob := (measureReal_union_le (μ := P) Bad Far).trans (add_le_add hBadR hFarR)
  have hgood : ∀ᵐ ω ∂P, ω ∉ Bad ∪ Far → X ω ≤ G ω + m / 4 := by
    filter_upwards [hopt, hfiniteL] with ω ⟨_, _, _, _, x, z, hopt', hx⟩ ⟨hl, _, _⟩
    intro hω
    have hnear : G ω + Z ω ≤ L := le_of_not_gt (fun hf => hω (Or.inr hf))
    have hx' : |regOffset t h a x| ≤ W :=
      reg_soft_near_of_penalty hL hk hq (abs_nonneg _) (by dsimp [M]; linarith) (hx.trans hnear)
    have hcst : (regStripCost μ t b aₚ a xₚ x ω).toReal ≤ (V + m / 8) * q :=
      le_of_not_gt fun hcst => hω (Or.inl ⟨x, hx', hcst⟩)
    have hcat := reg_soft_flat_le_concat μ t b hor hwp hwidth hwl xₚ x z ω hl
    have hh := mul_le_mul_of_nonneg_left (hcat.trans (add_le_add hcst le_rfl))
      (inv_nonneg.mpr hq.le)
    rw [mul_add, mul_comm (V + m / 8) q, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at hh
    have hpos : 0 ≤ M * |regOffset t h a x| / q ^ 2 := by positivity
    change X ω ≤ G ω + m / 4
    change X ω ≤ _ at hh
    change G ω = _ at hopt'
    linarith only [hh, hopt', hpos, hV]
  have hcompare := reg_soft_integral_comparison P hiX hiG hiX₂ hiG₂ (hmBad.union hmFar) hη
    (by positivity : 0 ≤ m / 4) hgood
  have hmeanG := reg_soft_mean_subtract_errors hm hT hD hX₂ hG₂ hprob (hmean.trans hcompare)
  have hec (ω : Config 1) : Real.exp (c * Z ω) ≤ Real.exp (cz * Z ω) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (hZa ω))
  have hie : Integrable (fun ω => Real.exp (c * Z ω)) P :=
    hiexp.mono' (hmZ.const_mul c).exp.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hec ω)
  refine ⟨?_, hiG, hiG₂, hie, (min_le_right _ _).trans hmeanG,
    hG₂.trans (le_max_left _ _), (integral_mono hie hiexp hec).trans
      (hexpm.trans (le_max_right _ _))⟩
  filter_upwards [hopt, hfinZ] with ω ⟨hb, ht, hn, hle, _⟩ hf
  exact ⟨hb, ht, hf, hn, hle⟩

/-- The soft mean and deficit bounds, conditional on the published upstream estimates. -/
theorem reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs
    (h_reg_measure_low_le_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        (∀ k : ℕ, 1 ≤ k → k ≤ s →
          P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
          P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
        (∀ v : ℝ, 1 ≤ v →
          P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
          P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
            ENNReal.ofReal (C * Real.exp (-(c₁ * v)))))
    (h_reg_flat_mean_fourth_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
          let X := fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal
          c * scaleR μ s t ≤ (∫ ω, X ω ∂P) ∧
          (∫ ω, |X ω| ^ 4 ∂P) ≤ C * scaleR μ s t ^ 4)
    (h_reg_tangent_connection_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
          ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
            let q := scaleR μ m t
            P {ω | ∃ y : Vertex 1,
              |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
              |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
              C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_scaleR_growth_and_isC1HolderOnCircle : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      IsC1HolderOnCircle μ (1 / 2) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a₀ M c C : ℝ, 0 < a₀ ∧ M > 2 * a₀ + 1 ∧ 0 < c ∧ 0 < C ∧
      ∃ (N : ℕ) (_hN : 2 ≤ N),
      ∀ t : ℝ, |t| ≤ 1 → ∀ (s : ℕ) (_hs : N ≤ s), ∀ h : ℝ, ∀ a a' : ℤ, |a' - a| = s →
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        let hq : 0 < q := (Provider.scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
        let G := fun ω => (regSoft μ t b M h q hq a a' ω).toReal
        let Z := fun ω => (regDeficit μ t b a₀ h q hq a a' ω).toReal
        (∀ᵐ ω ∂P,
          ⊥ < regSoft μ t b M h q hq a a' ω ∧ regSoft μ t b M h q hq a a' ω < ⊤ ∧
          regDeficit μ t b a₀ h q hq a a' ω < ⊤ ∧ 0 ≤ Z ω ∧ -Z ω ≤ G ω) ∧
        Integrable G P ∧ Integrable (fun ω => (G ω) ^ 2) P ∧
        Integrable (fun ω => Real.exp (c * Z ω)) P ∧
        c ≤ (∫ ω, G ω ∂P) ∧ (∫ ω, (G ω) ^ 2 ∂P) ≤ C ∧
        (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C :=
  reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs_core h_reg_measure_low_le_of_atom_lt_half
    h_reg_flat_mean_fourth_of_atom_lt_half h_reg_tangent_connection_of_atom_lt_half
    h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ

/-- The soft cost is measurable as a function of the restricted strip field. -/
theorem exists_regSoft_measurable_eq_comp (μ : PtNorm 1) (t b M h q : ℝ)
    (hq : 0 < q) (a a' : ℤ) :
    ∃ f : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → EReal, Measurable f ∧
      ∀ ω, regSoft μ t b M h q hq a a' ω = f (stripRestrict (min a a') (max a a') ω) := by
  choose f hm hf using exists_regStripCost_measurable_eq_comp μ t b a a'
  refine ⟨fun ρ => ⨅ x : ℤ, ⨅ z : ℤ, ((q⁻¹ : ℝ) : EReal) * f x z ρ +
    ((M * |regOffset t h a x| / q ^ 2 : ℝ) : EReal), ?_, fun ω => ?_⟩
  · exact Measurable.iInf fun x => Measurable.iInf fun z =>
      ((hm x z).const_mul _).add_const _
  · simp only [regSoft, hf]

/-- The deficit is measurable as a function of the restricted strip field. -/
theorem exists_regDeficit_measurable_eq_comp (μ : PtNorm 1) (t b a₀ h q : ℝ)
    (hq : 0 < q) (a a' : ℤ) :
    ∃ f : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → EReal, Measurable f ∧
      ∀ ω, regDeficit μ t b a₀ h q hq a a' ω = f (stripRestrict (min a a') (max a a') ω) := by
  choose f hm hf using exists_regStripCost_measurable_eq_comp μ t b a a'
  refine ⟨fun ρ => ⨆ x : ℤ, ⨆ z : ℤ, max 0
    (((a₀ * |regOffset t h a' z| / q ^ 2 - 2 * a₀ * |regOffset t h a x| / q ^ 2 : ℝ) : EReal) -
      ((q⁻¹ : ℝ) : EReal) * f x z ρ), ?_, fun ω => ?_⟩
  · simp only [sub_eq_add_neg]
    exact Measurable.iSup fun x => Measurable.iSup fun z =>
      measurable_const.max (((hm x z).const_mul _).neg.const_add _)
  · simp only [regDeficit, hf]

end FPPLattice

end
