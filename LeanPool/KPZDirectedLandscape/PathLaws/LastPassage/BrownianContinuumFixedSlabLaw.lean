/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitSpatialStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAffineRowLaw

/-! # Brownian continuum fixed slab law -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The finite fixed-slab readout has the transformed unit-slab law, by
`brownian_fixed_slab_readout_identity` and `brownianAffineRows_joint_law`
(DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_finite_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    {m : ℕ} (x y : Fin m → ℝ) (n t s : ℝ) (hn : 1 ≤ n) (hts : t < s)
    (hd : 1 ≤ ⌊s * n⌋ - ⌊t * n⌋)
    (ho : ∀ i, t + 2 * x i * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y i * n ^ (-(1 : ℝ) / 3)) :
    let d : ℤ := ⌊s * n⌋ - ⌊t * n⌋
    let L : ℝ := (d : ℝ) / n
    let X := fun i => x i * L ^ (-(2 : ℝ) / 3)
    let Y := fun i => y i * L ^ (-(2 : ℝ) / 3) + ((s - t) / L - 1) *
      (d : ℝ) ^ ((1 : ℝ) / 3) / 2
    μ.map (fun ω i => brownianPublicContinuumReadout B n (x i) (y i) t s hn hts
      (by omega) (ho i) ω) =
    μ.map (fun ω i => L ^ ((1 : ℝ) / 3) *
      brownianPublicContinuumReadout B (d : ℝ) (X i) (Y i) 0 1
        (by exact_mod_cast hd) (by norm_num)
        (by simp only [one_mul, zero_mul, Int.floor_intCast, Int.floor_zero]; omega)
        (brownian_fixed_slab_unit_order n (x i) (y i) t s hn hd (ho i)) ω -
      n ^ ((2 : ℝ) / 3) * ((s - t) - L)) := by
  intro d L X Y
  have hL : 0 < L := by
    apply div_pos
    · exact_mod_cast (show (0 : ℤ) < d by dsimp [d]; omega)
    · linarith
  let R := fun ω j => brownianAffinePath t L hL (B (j + -⌊t * n⌋) ω)
  let S := fun ω j => B j ω
  let F := fun v : ℤ → C(ℝ, ℝ) => fun i => L ^ ((1 : ℝ) / 3) *
    brownianPublicContinuumReadout (fun j (_ : Unit) => v j) (d : ℝ) (X i) (Y i) 0 1
      (by exact_mod_cast hd) (by norm_num)
      (by simp only [one_mul, zero_mul, Int.floor_intCast, Int.floor_zero]; omega)
      (brownian_fixed_slab_unit_order n (x i) (y i) t s hn hd (ho i)) () -
    n ^ ((2 : ℝ) / 3) * ((s - t) - L)
  -- The unit readout is a measurable finite product of row-array maps.
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (measurable_const.mul (measurable_continuumReadout_rows _ _ _ _ _ _ _ _ _)).sub
      measurable_const
  have hS : AEMeasurable S μ := AEMeasurable.of_eval fun j =>
    (hB j).aemeasurable_and_zero_provider.1
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun j =>
    (continuous_brownianAffinePath t L hL).measurable.comp_aemeasurable
      ((hB (j + -⌊t * n⌋)).aemeasurable_and_zero_provider.1)
  -- Identify the deterministic identity's path formula at every point.
  have hp (j : ℤ) (ω : Ω) : brownianAffinePath t L hL (B (j + -⌊t * n⌋) ω) =
      ⟨fun u => (B (j - ⌊t * n⌋) ω (t + L * u) - B (j - ⌊t * n⌋) ω t) / Real.sqrt L,
        (((B (j - ⌊t * n⌋) ω).continuous.comp
          (continuous_const.add (continuous_const.mul continuous_id))).sub
            continuous_const).div_const _⟩ := by
    ext u
    simp only [brownianAffinePath, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.comp_apply, reanchorPath, ContinuousMap.coe_mk]
    rw [add_comm (L * u) t, sub_eq_add_neg, div_eq_mul_inv]
    ring
  have he : (fun ω i => brownianPublicContinuumReadout B n (x i) (y i) t s hn hts
      (by omega) (ho i) ω) = F ∘ R := by
    funext ω i
    have h := brownian_fixed_slab_readout_identity B n (x i) (y i) t s hn hts hd (ho i) ω
    dsimp only at h
    dsimp [F, R, Function.comp_def]
    have ht : (fun j (ω : Ω) => (⟨fun u =>
        (B (j - ⌊t * n⌋) ω (t + L * u) - B (j - ⌊t * n⌋) ω t) / Real.sqrt L,
        (((B (j - ⌊t * n⌋) ω).continuous.comp
          (continuous_const.add (continuous_const.mul continuous_id))).sub
            continuous_const).div_const _⟩ : C(ℝ, ℝ))) =
        (fun j ω => brownianAffinePath t L hL (B (j + -⌊t * n⌋) ω)) := by
      funext j ω
      exact (hp j ω).symm
    change brownianPublicContinuumReadout B n (x i) (y i) t s hn hts _ _ ω =
      L ^ ((1 : ℝ) / 3) * brownianPublicContinuumReadout
        (fun j (_ : Ω) => brownianAffinePath t L hL (B (j + -⌊t * n⌋) ω))
        (d : ℝ) (X i) (Y i) 0 1 (by exact_mod_cast hd) (by norm_num)
        (by simp only [one_mul, zero_mul, Int.floor_intCast, Int.floor_zero]; omega)
        (brownian_fixed_slab_unit_order n (x i) (y i) t s hn hd (ho i)) ω - _
    rw [ht] at h
    exact h
  -- Apply the common measurable vector map to the joint row law.
  rw [he]
  change μ.map (F ∘ R) = μ.map (F ∘ S)
  rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hS]
  exact congrArg (Measure.map F) (brownianAffineRows_joint_law μ B hB hind t L hL (-⌊t * n⌋))


/-- The finite fixed-slab law applies eventually at natural scales, by
`finiteContinuumEvaluation_eventually_guards` and
`brownian_fixed_slab_rows_eventually_pos` (DOV `D:directed-landscape`). -/
theorem brownian_fixed_slab_finite_law_eventually {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    {m : ℕ} (x y : Fin m → ℝ) (t s : ℝ) (hts : t < s) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (hn : 1 ≤ (n : ℝ)) (hd : 1 ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋)
        (ho : ∀ i, t + 2 * x i * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
          s + 2 * y i * (n : ℝ) ^ (-(1 : ℝ) / 3)),
      let d : ℤ := ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋
      let L : ℝ := (d : ℝ) / n
      let X := fun i => x i * L ^ (-(2 : ℝ) / 3)
      let Y := fun i => y i * L ^ (-(2 : ℝ) / 3) + ((s - t) / L - 1) *
        (d : ℝ) ^ ((1 : ℝ) / 3) / 2
      μ.map (fun ω i => brownianPublicContinuumReadout B n (x i) (y i) t s hn hts
        (by omega) (ho i) ω) =
      μ.map (fun ω i => L ^ ((1 : ℝ) / 3) *
        brownianPublicContinuumReadout B (d : ℝ) (X i) (Y i) 0 1
          (by exact_mod_cast hd) (by norm_num)
          (by simp only [one_mul, zero_mul, Int.floor_intCast, Int.floor_zero]; omega)
          (brownian_fixed_slab_unit_order n (x i) (y i) t s hn hd (ho i)) ω -
        (n : ℝ) ^ ((2 : ℝ) / 3) * ((s - t) - L)) := by
  let z : Fin m → {z : Fin 4 → ℝ // z 2 < z 3} := fun i => ⟨![x i, y i, t, s], by simpa using hts⟩
  -- Obtain one scale at which every physical spatial guard holds.
  filter_upwards [finiteContinuumEvaluation_eventually_guards z,
    brownian_fixed_slab_rows_eventually_pos t s hts] with n hg hd
  have ho : ∀ i, t + 2 * x i * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y i * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro i
    simpa [z] using (hg.2 i).2.2
  -- Apply the finite-scale transfer at the common index.
  exact ⟨hg.1, hd, ho, brownian_fixed_slab_finite_law μ B hB hind x y n t s hg.1 hts hd ho⟩

end PathLaws.DL
