/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation

/-! # Cutoff domain -/

@[expose] public section

/-!
# Absolute terminal cutoffs on their integral domains

The literal cutoff from pinned ZH-E6 §3–4 is applied at every level.
Its range bounds give integrability; its short-jump plateau gives a strictly
positive partition, including the terminal point mass. Normalization then
gives a probability measure before any kernel is defined.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF

/-- The absolute cutoff equals one on every short terminal displacement;
pinned ZH-E6 §4, including the zero displacement at terminal level. -/
theorem cutoff_short_plateau (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    StationaryOneLevel.scaledCutoff χ L (u.val + t) = 1 := by
  have hL : 0 < L.val := lt_trans (by positivity : (0 : ℝ) < A + 1) L.property
  apply hχ.2.2.2.1
  rw [abs_div, abs_of_pos hL, div_le_one hL]
  have hu : |u.val| ≤ (A : ℝ) := abs_le.mpr u.property
  calc
    |u.val + t| ≤ |u.val| + |t| := abs_add_le _ _
    _ ≤ (A : ℝ) + 1 := add_le_add hu (by rwa [abs_of_nonneg ht])
    _ ≤ L.val := L.property.le

/-- The Hamiltonian weight multiplied by the absolute terminal cutoff;
pinned ZH-E6 §4, with Z's `eq:mollified-polymer` normalization. -/
noncomputable def cutoffWeight {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : ℝ :=
  StationaryOneLevel.scaledCutoff χ L (u.val + jump γ (Fin.last (n - k.val))) *
    weight β M.val u.val k γ

/-- The cutoff weight is continuous in the replica;
pinned ZH-E6 §4, Z, `eq:mollified-polymer`. -/
theorem cutoff_weight_continuous {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : Continuous (cutoffWeight M A χ L u k) := by
  have hj : Continuous (fun γ : JumpTimes (n - k.val) =>
      jump γ (Fin.last (n - k.val))) := by
    unfold jump
    split
    · exact continuous_const
    · exact continuous_apply _
  exact (hχ.1.continuous.comp ((continuous_const.add hj).div_const L.val)).mul
    (Real.continuous_exp.comp ((continuous_H M.val u.val k).const_mul β.val))

/-- The bounded cutoff preserves integrability and its plateau preserves
strict positivity; pinned ZH-E6 §4, the domain preceding (6)–(9). -/
theorem cutoff_integral_domain {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    Integrable (cutoffWeight M A χ L u k) (reference β (n - k.val)) ∧
    0 < normalization β (n - k.val) *
      ∫ γ, cutoffWeight M A χ L u k γ ∂reference β (n - k.val) := by
  have hn (γ : JumpTimes (n - k.val)) : 0 ≤ cutoffWeight M A χ L u k γ :=
    mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _)
  -- The range bound transfers the existing model's integrable weight.
  have hi : Integrable (cutoffWeight M A χ L u k) (reference β (n - k.val)) := by
    apply (M.property u.val k).1.mono'
      (cutoff_weight_continuous M A χ hχ L u k).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun γ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn γ)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (hχ.2.2.1 _).2
  -- The short-terminal set has positive reference mass, also for zero jumps.
  have hsupport : 0 < (reference β (n - k.val)) (Function.support (cutoffWeight M A χ L u k)) := by
    apply lt_of_lt_of_le (reference_subunit_pos β (n - k.val))
    apply measure_mono_ae
    filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
    intro hshort
    have ht : 0 ≤ jump γ (Fin.last (n - k.val)) := by
      have h := hγ (show (0 : Fin (n - k.val + 1)) ≤ Fin.last (n - k.val) from Fin.zero_le _)
      rwa [jump_zero] at h
    change cutoffWeight M A χ L u k γ ≠ 0
    unfold cutoffWeight
    rw [cutoff_short_plateau A χ hχ L u _ ht hshort.le, one_mul]
    exact (Real.exp_pos _).ne'
  have hp : 0 < ∫ γ, cutoffWeight M A χ L u k γ ∂reference β (n - k.val) :=
    (integral_pos_iff_support_of_nonneg hn hi).mpr hsupport
  exact ⟨hi, mul_pos (inv_pos.mpr (pow_pos β.property _)) hp⟩

/-- The cutoff partition takes values in the strictly positive reals;
pinned ZH-E6 §4, Z, `eq:mollified-polymer`. -/
noncomputable def cutoffPartition {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : PositiveReal :=
  ⟨normalization β (n - k.val) *
      ∫ γ, cutoffWeight M A χ L u k γ ∂reference β (n - k.val),
    (cutoff_integral_domain M A χ hχ L u k).2⟩

/-- The normalized reference density of the cutoff Gibbs law;
pinned ZH-E6 §4, Z, `eq:Q`. -/
noncomputable def cutoffDensity {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : ℝ :=
  normalization β (n - k.val) * cutoffWeight M A χ L u k γ /
    (cutoffPartition M A χ hχ L u k).val

/-- The cutoff Gibbs law on its proved positive integral domain;
pinned ZH-E6 §4, Z, `eq:Q`. -/
noncomputable def cutoffQ {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : Measure (JumpTimes (n - k.val)) :=
  (reference β (n - k.val)).withDensity
    (fun γ => ENNReal.ofReal (cutoffDensity M A χ hχ L u k γ))

/-- The cutoff density is nonnegative, integrable, and of mass one;
pinned ZH-E6 §4, normalization of the cutoff law. -/
theorem cutoff_probability {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) :
    (∀ γ, 0 ≤ cutoffDensity M A χ hχ L u k γ) ∧
    Integrable (cutoffDensity M A χ hχ L u k) (reference β (n - k.val)) ∧
    IsProbabilityMeasure (cutoffQ M A χ hχ L u k) := by
  have hz := (cutoffPartition M A χ hχ L u k).property
  have hi : Integrable (cutoffDensity M A χ hχ L u k) (reference β (n - k.val)) :=
    ((cutoff_integral_domain M A χ hχ L u k).1.const_mul
      (normalization β (n - k.val))).div_const (cutoffPartition M A χ hχ L u k).val
  have hn (γ : JumpTimes (n - k.val)) : 0 ≤ cutoffDensity M A χ hχ L u k γ :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (mul_nonneg (hχ.2.2.1 _).1 (Real.exp_nonneg _))) hz.le
  have hmass : (∫ γ, cutoffDensity M A χ hχ L u k γ ∂reference β (n - k.val)) = 1 := by
    unfold cutoffDensity
    rw [integral_div, integral_const_mul]
    exact div_self hz.ne'
  refine ⟨hn, hi, ⟨?_⟩⟩
  change ((reference β (n - k.val)).withDensity _ univ) = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    hmass, ENNReal.ofReal_one]

/-- At terminal level the cutoff weight equals the original weight;
pinned ZH-E6 §4, Z, `eq:top`. -/
theorem cutoff_weight_terminal {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A) :
    cutoffWeight M A χ L u (Fin.last n) = weight β M.val u.val (Fin.last n) := by
  funext γ
  have ht : jump γ (Fin.last (n - (Fin.last n).val)) = 0 := by
    have hm : n - (Fin.last n).val = 0 := Nat.sub_self n
    have hj : Fin.last (n - (Fin.last n).val) = 0 := by apply Fin.ext; exact hm
    rw [hj, jump_zero]
  unfold cutoffWeight
  rw [ht, cutoff_short_plateau A χ hχ L u 0 le_rfl zero_le_one, one_mul]

/-- The positive terminal cutoff partition is the original partition;
pinned ZH-E6 §4, Z, `eq:top`. -/
theorem cutoff_partition_terminal {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A) :
    (cutoffPartition M A χ hχ L u (Fin.last n)).val = Z M u.val (Fin.last n) := by
  change normalization β _ * ∫ γ, cutoffWeight M A χ L u (Fin.last n) γ ∂reference β _ = _
  rw [cutoff_weight_terminal M A χ hχ L u]
  rfl

/-- The terminal cutoff Gibbs law is unchanged;
pinned ZH-E6 §4, Z, `eq:top`. -/
theorem cutoff_Q_terminal {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ≥0) (χ : ℝ → ℝ)
    (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A) :
    cutoffQ M A χ hχ L u (Fin.last n) = Q M u.val (Fin.last n) := by
  unfold cutoffQ cutoffDensity
  rw [cutoff_partition_terminal M A χ hχ L u, cutoff_weight_terminal M A χ hχ L u]
  rfl

end PathLaws.StationaryOCY.BF
