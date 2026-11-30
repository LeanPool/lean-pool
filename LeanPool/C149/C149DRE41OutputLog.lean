/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OrderedCongruence

/-!
DRE41 fixed finite-exponent OUTPUT logarithm checkpoint.
Only fixed finite complex congruences are treated here. No noisy-preparation,
physical comparison trace, exact-input calibration or optimizer equality is claimed.
The adjacent-gap layer sum keeps ties and zero rates without separation.
-/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Topology

namespace C149.DRE41.OutputLog
open C149.OrderedTriangular C149.InverseDualQR
variable {n : ℕ}

/-- Inclusive rate cutoff; repeated rates are retained together. -/
def rateProjection (ρ : Fin (n + 1) → ℝ) (r : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.diagonal fun i => if r ≤ ρ i then 1 else 0

/-- Adjacent descending-rate gap. Ties contribute exactly zero. -/
def rateGap (ρ : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  diagonalSequence ρ k - diagonalSequence ρ (k+1)

/-- Fixed inverse-dual cutoff projector, independent of the large parameter. -/
def dualRateProjection (ρ : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (r : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  C149.SpectralGapConcrete.gramSupportProjection
    ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * rateProjection ρ r * (E : Matrix _ _ ℂ)ᴴ))

/-- Finite layer-cake operator: last-rate full-space layer and adjacent gaps. -/
def rateLayerOperator (ρ : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  diagonalSequence ρ n • (1 : Matrix _ _ ℂ) +
    ∑ k ∈ Finset.range n, rateGap ρ k • dualRateProjection ρ E V (diagonalSequence ρ k)

/-- Literal finite exponential model after congruence. -/
def exponentialModel (ρ : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (T : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  V * (E : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (Real.exp (-T * ρ i) : ℂ)) *
    (E : Matrix _ _ ℂ)ᴴ * Vᴴ

lemma weighted_rateProjection_eq_prefix (ρ : Fin (n + 1) → ℝ)
    (hρ : Antitone ρ) (k : ℕ) (hk : k < n) :
    rateGap ρ k • rateProjection ρ (diagonalSequence ρ k) =
      rateGap ρ k • ((1 : Matrix _ _ ℂ) - tailProjection n k) := by
  by_cases hz : rateGap ρ k = 0
  · simp [hz]
  let i₀ : Fin (n+1) := ⟨k, by omega⟩
  let i₁ : Fin (n+1) := ⟨k+1, by omega⟩
  have h₀ : diagonalSequence ρ k = ρ i₀ := by
    simp [diagonalSequence, i₀, Nat.min_eq_left (by omega : k ≤ n)]
  have h₁ : diagonalSequence ρ (k+1) = ρ i₁ := by
    simp [diagonalSequence, i₁, Nat.min_eq_left (by omega : k+1 ≤ n)]
  have hstep : ρ i₁ < ρ i₀ := by
    have hle : ρ i₁ ≤ ρ i₀ := hρ (by simp [i₀, i₁])
    have hne : ρ i₁ ≠ ρ i₀ := by
      intro heq
      exact hz (by simp [rateGap, h₀, h₁, heq])
    exact lt_of_le_of_ne hle hne
  have hcut (i : Fin (n+1)) : diagonalSequence ρ k ≤ ρ i ↔ ¬ k < i.val := by
    rw [h₀]
    constructor
    · intro hi hki
      have hh : ρ i ≤ ρ i₁ := hρ (by change k+1 ≤ i.val; omega)
      linarith
    · intro hi
      exact hρ (by change i.val ≤ k; omega)
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : k < i.val <;>
      simp [rateProjection, tailProjection, hcut, hi]
  · simp [rateProjection, tailProjection, hij]

/-- Exact finite layer-cake identity. Zero and repeated rates are included;
nonnegativity is only needed later to interpret the layers as positive weights. -/
theorem diagonal_eq_rate_layers (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ) :
    Matrix.diagonal (fun i => (ρ i : ℂ)) =
      diagonalSequence ρ n • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) +
        ∑ k ∈ Finset.range n, rateGap ρ k • rateProjection ρ (diagonalSequence ρ k) := by
  have hgap : (∑ k ∈ Finset.range n, rateGap ρ k) =
      diagonalSequence ρ 0 - diagonalSequence ρ n := by
    calc
      _ = -(∑ k ∈ Finset.range n,
          (diagonalSequence ρ (k+1) - diagonalSequence ρ k)) := by
        simp only [rateGap, Finset.sum_sub_distrib]
        ring
      _ = _ := by rw [Finset.sum_range_sub]; ring
  have hsum : (∑ k ∈ Finset.range n,
      rateGap ρ k • rateProjection ρ (diagonalSequence ρ k)) =
      ∑ k ∈ Finset.range n, rateGap ρ k • ((1 : Matrix _ _ ℂ) - tailProjection n k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact weighted_rateProjection_eq_prefix ρ hρ k (Finset.mem_range.mp hk)
  rw [hsum]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hgap]
  have hd := diagonal_eq_layers ρ
  have hneg (k : ℕ) : diagonalSequence ρ (k+1) - diagonalSequence ρ k =
      -rateGap ρ k := by unfold rateGap; ring
  simp_rw [hneg, neg_smul, Finset.sum_neg_distrib] at hd
  rw [hd]
  module

lemma cutoffProjection_exp_eq_rateProjection (ρ : Fin (n + 1) → ℝ)
    (T r : ℝ) (hT : 0 < T) :
    cutoffProjection (fun i => Real.exp (-T * ρ i)) (Real.exp (-T * r)) =
      rateProjection ρ r := by
  have hcut (i : Fin (n+1)) : Real.exp (-T * ρ i) ≤ Real.exp (-T * r) ↔ r ≤ ρ i := by
    rw [Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith
  ext i j
  simp only [cutoffProjection, rateProjection, hcut]

lemma rateLayerOperator_eq_unitary (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (E U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (T : ℝ) (hT : 0 < T)
    (hflags : ∀ eps : ℝ,
      C149.SpectralGapConcrete.gramSupportProjection
        ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) *
          cutoffProjection (fun i => Real.exp (-T * ρ i)) eps * (E : Matrix _ _ ℂ)ᴴ)) =
        (U : Matrix _ _ ℂ) * cutoffProjection (fun i => Real.exp (-T * ρ i)) eps *
          (U : Matrix _ _ ℂ)ᴴ) :
    rateLayerOperator ρ E V =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (ρ i : ℂ)) * (U : Matrix _ _ ℂ)ᴴ := by
  have hf (r : ℝ) : dualRateProjection ρ E V r =
      (U : Matrix _ _ ℂ) * rateProjection ρ r * (U : Matrix _ _ ℂ)ᴴ := by
    simpa only [dualRateProjection, cutoffProjection_exp_eq_rateProjection ρ T r hT] using
      hflags (Real.exp (-T * r))
  have hU : (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * (U : Matrix _ _ ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  rw [diagonal_eq_rate_layers ρ hρ]
  simp only [rateLayerOperator, hf, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hU]

/-- For nonnegative rates the finite layer sum is a positive semidefinite operator.
This includes full occupancy and empty active configurations. -/
theorem rateLayerOperator_posSemidef (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (hρ₀ : ∀ i, 0 ≤ ρ i) (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V) :
    (rateLayerOperator ρ E V).PosSemidef := by
  have hmono : Monotone (fun i => Real.exp (-(1 : ℝ) * ρ i)) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    have hh := hρ hij
    linarith
  obtain ⟨U, hflags⟩ := C149.InverseDualFlags.ordered_inverse_dual_flags
    (fun i => Real.exp (-(1 : ℝ) * ρ i)) hmono E V hV
  rw [rateLayerOperator_eq_unitary ρ hρ E U V 1 (by norm_num) hflags]
  have hd : (Matrix.diagonal (fun i => (ρ i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0 : ℂ) ≤ (ρ i : ℂ)
      exact Complex.zero_le_real.mpr (hρ₀ i))
  exact hd.mul_mul_conjTranspose_same _

@[simp] theorem rateLayerOperator_zero (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    rateLayerOperator (fun _ => 0) E V = 0 := by
  simp [rateLayerOperator, rateGap, diagonalSequence]

/-- Uniform fixed-exponent CFC-log sandwich. The same explicit K works for
all T>0 although the inherited QR unitary may be selected separately at each T.
No moving-projector continuity, separated rates or strict positivity of rates
is assumed. The zero-dimensional active frame is encoded by all-zero rates. -/
theorem fixed_exponent_log_sandwich (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hlo : α • (1 : Matrix _ _ ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ β • (1 : Matrix _ _ ℂ)) :
    ∀ T : ℝ, 0 < T →
      (-T) • rateLayerOperator ρ E V + Real.log α • (1 : Matrix _ _ ℂ) ≤
        CFC.log (exponentialModel ρ E V T) ∧
      CFC.log (exponentialModel ρ E V T) ≤
        (-T) • rateLayerOperator ρ E V + Real.log β • (1 : Matrix _ _ ℂ) := by
  intro T hT
  have hmono : Monotone (fun i => Real.exp (-T * ρ i)) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    have hh := hρ hij
    nlinarith
  obtain ⟨U, hflags, _, _, hloglo, hloghi⟩ :=
    C149.OrderedCongruence.ordered_dual_flags_log_sandwich
      (fun i => Real.exp (-T * ρ i)) (fun i => Real.exp_pos _) hmono
      E V hV α β hα hβ hlo hhi
  have hK := rateLayerOperator_eq_unitary ρ hρ E U V T hT hflags
  have hlog : (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => (Real.log (Real.exp (-T * ρ i)) : ℂ)) *
      (U : Matrix _ _ ℂ)ᴴ = (-T) • rateLayerOperator ρ E V := by
    have hd : Matrix.diagonal (fun i => (Real.log (Real.exp (-T * ρ i)) : ℂ)) =
        (-T) • Matrix.diagonal (fun i => (ρ i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, hK]
  exact ⟨by simpa only [exponentialModel, hlog] using hloglo,
    by simpa only [exponentialModel, hlog] using hloghi⟩

/-- Quantitative operator norm error before normalization. -/
theorem fixed_exponent_log_error (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hlo : α • (1 : Matrix _ _ ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ β • (1 : Matrix _ _ ℂ))
    (T : ℝ) (hT : 0 < T) :
    ‖CFC.log (exponentialModel ρ E V T) - (-T) • rateLayerOperator ρ E V‖ ≤
      max |Real.log α| |Real.log β| := by
  obtain ⟨hl, hu⟩ := fixed_exponent_log_sandwich ρ hρ E V hV α β hα hβ hlo hhi T hT
  have hlo' : Real.log α • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤
      CFC.log (exponentialModel ρ E V T) - (-T) • rateLayerOperator ρ E V := by
    exact (le_sub_iff_add_le).2 (by simpa only [add_comm] using hl)
  have hhi' : CFC.log (exponentialModel ρ E V T) - (-T) • rateLayerOperator ρ E V ≤
      Real.log β • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
    exact (sub_le_iff_le_add).2 (by simpa only [add_comm] using hu)
  have hsa : IsSelfAdjoint
      (CFC.log (exponentialModel ρ E V T) - (-T) • rateLayerOperator ρ E V) :=
    IsSelfAdjoint.of_ge hlo' (by cfc_tac)
  have hh := IsSelfAdjoint.norm_le_max_of_le_of_le hlo' hhi' hsa
  simpa only [norm_smul, Real.norm_eq_abs, norm_one, mul_one] using hh

/-- O(1/T) normalized CFC-log error with the explicit fixed inverse-dual K. -/
theorem fixed_exponent_normalized_log_error (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hlo : α • (1 : Matrix _ _ ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ β • (1 : Matrix _ _ ℂ))
    (T : ℝ) (hT : 0 < T) :
    ‖(-(T⁻¹)) • CFC.log (exponentialModel ρ E V T) - rateLayerOperator ρ E V‖ ≤
      max |Real.log α| |Real.log β| / T := by
  have heq : (-(T⁻¹)) • CFC.log (exponentialModel ρ E V T) - rateLayerOperator ρ E V =
      (-(T⁻¹)) • (CFC.log (exponentialModel ρ E V T) - (-T) • rateLayerOperator ρ E V) := by
    rw [smul_sub, smul_smul]
    have hc : -(T⁻¹) * (-T) = (1 : ℝ) := by field_simp
    rw [hc, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hT]
  have hh := fixed_exponent_log_error ρ hρ E V hV α β hα hβ hlo hhi T hT
  have hs := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT.le)
  simpa only [div_eq_mul_inv, mul_comm] using hs

/-- The literal normalized CFC logarithm tends in operator norm to the fixed
inverse-dual finite layer sum. -/
theorem fixed_exponent_normalized_log_tendsto (ρ : Fin (n + 1) → ℝ) (hρ : Antitone ρ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hlo : α • (1 : Matrix _ _ ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ β • (1 : Matrix _ _ ℂ)) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) • CFC.log (exponentialModel ρ E V T))
      atTop (𝓝 (rateLayerOperator ρ E V)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hb : ∀ᶠ T : ℝ in atTop,
      ‖(-(T⁻¹)) • CFC.log (exponentialModel ρ E V T) - rateLayerOperator ρ E V‖ ≤
        max |Real.log α| |Real.log β| / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact fixed_exponent_normalized_log_error ρ hρ E V hV α β hα hβ hlo hhi T hT
  have hc : Tendsto (fun T : ℝ => max |Real.log α| |Real.log β| / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul
        (max |Real.log α| |Real.log β|)
  exact squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hb hc

end C149.DRE41.OutputLog
