/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.CoerciveTails

/-! # Pathwise limit -/

@[expose] public section

/-!
# Pathwise zero-temperature convergence

R, `FE_blpp`: common compact maximizers, the compact Laplace principle,
and an exponentially small tail give the locally uniform limit `as_zero`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

private theorem logarithmic_tail_bound (I T β d : ℝ)
    (hI : 0 < I) (hT : 0 ≤ T) (hβ : 1 ≤ β) (hd : T / I ≤ d) :
    |β⁻¹ * Real.log (I + T) - β⁻¹ * Real.log I| ≤ d := by
  have hr : 0 ≤ T / I := div_nonneg hT hI.le
  have hpos : 0 < 1 + T / I := by linarith only [hr]
  have he : I + T = I * (1 + T / I) := by field_simp
  have hl : Real.log (I + T) = Real.log I + Real.log (1 + T / I) := by
    rw [he, Real.log_mul hI.ne' hpos.ne']
  have hl0 : 0 ≤ Real.log (1 + T / I) := Real.log_nonneg (by linarith only [hr])
  have hl1 : Real.log (1 + T / I) ≤ T / I := by
    have hh := Real.log_le_sub_one_of_pos hpos
    linarith only [hh]
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hβ1 : β⁻¹ ≤ 1 := (inv_le_one₀ hβ0).mpr hβ
  calc
    _ = β⁻¹ * Real.log (1 + T / I) := by
      rw [hl, mul_add, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hβ0.le) hl0)]
    _ ≤ Real.log (1 + T / I) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ1 hl0
    _ ≤ T / I := hl1
    _ ≤ d := hd

/-- A polynomially bounded environment has a continuous last-passage
profile, and its free energies converge uniformly on every compact set;
R, `FE_blpp`, `unif_coer`, `comp_lap`, and `as_zero`.
The dependency is the approved compact Laplace principle. -/
theorem free_energy_zero_temperature_pathwise_of_deps
    (compact_laplace : ∀ (n : ℕ+) (α : ℝ)
      (M : R.Model α n.val) (J : Set ℝ) (_hJ : IsCompact J)
      (R₀ : ℝ) (_hR₀ : 0 < R₀),
      let K : Set (JumpTimes n.val) :=
        {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ R₀}
      let h : ℝ → JumpTimes n.val → ℝ :=
        fun u γ => R.H α M.val u γ - jump γ (Fin.last n.val)
      let I : PositiveReal → ℝ → ℝ :=
        fun β u => ∫ γ in K ∩ simplex n.val, Real.exp (β.val * h u γ)
      let L₀ : ℝ → ℝ :=
        fun u => sSup (Set.range (fun γ : K => h u γ.val))
      (∀ β u,
        IntegrableOn (fun γ => Real.exp (β.val * h u γ)) (K ∩ simplex n.val) ∧
          0 < I β u) ∧
      Filter.Tendsto
        (fun β => StationaryOneLevel.compactError J
          (fun u => β.val⁻¹ * Real.log (I β u)) L₀)
        R.zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (J : Set ℝ) (hJ : IsCompact J) :
    Continuous (R.L M) ∧
    Filter.Tendsto (fun β => R.uniformError M β 0 J)
      R.zeroTemperatureLimit (𝓝 0) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  -- Common compact maximizers give continuity, without a uniqueness assumption.
  refine ⟨Pathwise.continuous_last_passage α M A hA0 hb, ?_⟩
  obtain ⟨U, hU, hJU⟩ := hJ.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  have hJU' (u : ℝ) (hu : u ∈ J) : |u| ≤ U := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hJU hu
  obtain ⟨r, hr, b, _, hlower, heq, htail⟩ :=
    Pathwise.common_cutoff α M A hA0 hb U hU.le
  let K : Set (JumpTimes n.val) :=
    {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ r}
  let h : ℝ → JumpTimes n.val → ℝ :=
    fun u γ => R.H α M.val u γ - jump γ (Fin.last n.val)
  let I : PositiveReal → ℝ → ℝ :=
    fun β u => ∫ γ in K ∩ simplex n.val, Real.exp (β.val * h u γ)
  let T : PositiveReal → ℝ → ℝ :=
    fun β u => ∫ γ in simplex n.val \ K, Real.exp (β.val * h u γ)
  let L₀ : ℝ → ℝ := fun u => sSup (range (fun γ : K => h u γ.val))
  let E : PositiveReal → ℝ≥0∞ := fun β => StationaryOneLevel.compactError J
    (fun u => β.val⁻¹ * Real.log (I β u)) L₀
  -- The compact Laplace principle gives a uniform lower bound on its integral.
  obtain ⟨hI, hcompact⟩ := compact_laplace n α M J hJ r hr
  change Tendsto E R.zeroTemperatureLimit (𝓝 0) at hcompact
  have hsmall : ∀ᶠ β in R.zeroTemperatureLimit, E β ≤ ENNReal.ofReal (1 / 2) :=
    (ENNReal.tendsto_nhds_zero.mp hcompact) _ (by norm_num)
  have hβtop : Tendsto (fun β : PositiveReal => β.val) R.zeroTemperatureLimit atTop :=
    tendsto_comap
  have hβlarge : ∀ᶠ β : PositiveReal in R.zeroTemperatureLimit, 1 ≤ β.val :=
    hβtop.eventually (eventually_ge_atTop 1)
  let C : ℝ := ∫ γ in simplex n.val,
    Real.exp (-(1 / 4 : ℝ) * jump γ (Fin.last n.val))
  have hC : 0 ≤ C := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let d : PositiveReal → ℝ := fun β => C * Real.exp (-(3 / 2 : ℝ) * β.val)
  have hd0 (β : PositiveReal) : 0 ≤ d β := mul_nonneg hC (Real.exp_pos _).le
  -- The discarded tail has an exponentially small ratio to the compact integral.
  have hpoint : ∀ᶠ β in R.zeroTemperatureLimit, ∀ u ∈ J,
      |R.F M β u - R.L M u| ≤
        |β.val⁻¹ * Real.log (I β u) - L₀ u| + d β := by
    filter_upwards [hsmall, hβlarge] with β hsmallβ hβ u hu
    have hIpos : 0 < I β u := (hI β u).2
    have hE : |β.val⁻¹ * Real.log (I β u) - L₀ u| ≤ 1 / 2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      exact (le_iSup (fun x : J => ENNReal.ofReal
        (|β.val⁻¹ * Real.log (I β x.val) - L₀ x.val|)) ⟨u, hu⟩).trans hsmallβ
    have hL : R.L M u = L₀ u := heq u (hJU' u hu)
    have hlow : -b - 1 / 2 ≤ β.val⁻¹ * Real.log (I β u) := by
      have hh := (abs_le.mp hE).1
      have hbase := hlower u (hJU' u hu)
      rw [hL] at hbase
      linarith only [hh, hbase]
    have hlow' : Real.exp (β.val * (-b - 1 / 2)) ≤ I β u := by
      apply (Real.le_log_iff_exp_le hIpos).mp
      exact (le_inv_mul_iff₀ β.property).mp hlow
    have htail' : T β u ≤ Real.exp (β.val * (-b - 2)) * C :=
      (Pathwise.tail_integral_bound n α M r b u β hβ (htail u (hJU' u hu))).2.2
    have hratio : T β u / I β u ≤ d β := by
      apply (div_le_iff₀ hIpos).mpr
      calc
        _ ≤ Real.exp (β.val * (-b - 2)) * C := htail'
        _ = d β * Real.exp (β.val * (-b - 1 / 2)) := by
          dsimp only [d]
          rw [mul_comm (Real.exp (β.val * (-b - 2))) C, mul_assoc, ← Real.exp_add]
          congr 1
          congr 1
          ring
        _ ≤ d β * I β u := mul_le_mul_of_nonneg_left hlow' (hd0 β)
    -- Splitting the integral turns the tail ratio into a logarithmic error.
    have hsplit : I β u + T β u = R.Z M β u := by
      have hh := integral_inter_add_sdiff (Pathwise.compact_simplex n.val r).measurableSet
        (Pathwise.volume_partition n α M β u).1
      rw [inter_comm] at hh
      exact hh.trans (Pathwise.volume_partition n α M β u).2.symm
    have hF : R.F M β u = β.val⁻¹ * Real.log (I β u + T β u) := by
      change β.val⁻¹ * Real.log (R.Z M β u) = _
      rw [hsplit]
    have hT : 0 ≤ T β u := integral_nonneg fun _ => (Real.exp_pos _).le
    have hlog := logarithmic_tail_bound (I β u) (T β u) β.val (d β)
      hIpos hT hβ hratio
    rw [← hF] at hlog
    calc
      _ ≤ |R.F M β u - β.val⁻¹ * Real.log (I β u)| +
          |β.val⁻¹ * Real.log (I β u) - R.L M u| := abs_sub_le _ _ _
      _ ≤ d β + |β.val⁻¹ * Real.log (I β u) - L₀ u| := by
        rw [hL]
        exact add_le_add hlog le_rfl
      _ = _ := add_comm _ _
  -- Both the compact error and the explicit tail error vanish.
  have hexp : Tendsto (fun β : PositiveReal => Real.exp (-(3 / 2 : ℝ) * β.val))
      R.zeroTemperatureLimit (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hβtop.const_mul_atTop_of_neg (by norm_num))
  have hd : Tendsto d R.zeroTemperatureLimit (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul C
  have hsum : Tendsto (fun β => E β + ENNReal.ofReal (d β))
      R.zeroTemperatureLimit (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, add_zero] using hcompact.add (ENNReal.tendsto_ofReal hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hpoint] with β hβ
  change (⨆ u : J, ENNReal.ofReal (|R.F M β u.val - R.L M u.val|)) ≤ _
  apply iSup_le
  intro u
  calc
    _ ≤ ENNReal.ofReal (|β.val⁻¹ * Real.log (I β u.val) - L₀ u.val| + d β) :=
      ENNReal.ofReal_le_ofReal (hβ u.val u.property)
    _ = ENNReal.ofReal (|β.val⁻¹ * Real.log (I β u.val) - L₀ u.val|) +
        ENNReal.ofReal (d β) := ENNReal.ofReal_add (abs_nonneg _) (hd0 β)
    _ ≤ E β + ENNReal.ofReal (d β) := add_le_add
      (le_iSup (fun v : J => ENNReal.ofReal
        (|β.val⁻¹ * Real.log (I β v.val) - L₀ v.val|)) u) le_rfl

/-- Brownian environments satisfy the common polynomial envelope on one
event, so the compact-uniform zero-temperature limit holds almost surely;
R, `B_poly` and `as_zero`. -/
theorem free_energy_zero_temperature_ae_of_deps
    (compact_laplace : ∀ (n : ℕ+) (α : ℝ)
      (M : R.Model α n.val) (J : Set ℝ) (_hJ : IsCompact J)
      (R₀ : ℝ) (_hR₀ : 0 < R₀),
      let K : Set (JumpTimes n.val) :=
        {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ R₀}
      let h : ℝ → JumpTimes n.val → ℝ :=
        fun u γ => R.H α M.val u γ - jump γ (Fin.last n.val)
      let I : PositiveReal → ℝ → ℝ :=
        fun β u => ∫ γ in K ∩ simplex n.val, Real.exp (β.val * h u γ)
      let L₀ : ℝ → ℝ :=
        fun u => sSup (Set.range (fun γ : K => h u γ.val))
      (∀ β u,
        IntegrableOn (fun γ => Real.exp (β.val * h u γ)) (K ∩ simplex n.val) ∧
          0 < I β u) ∧
      Filter.Tendsto
        (fun β => StationaryOneLevel.compactError J
          (fun u => β.val⁻¹ * Real.log (I β u)) L₀)
        R.zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (α : ℝ)
    (P : Measure (R.Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i => fun M : R.Model α n.val => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) (_hJi : OrdConnected J) :
    ∀ᵐ M ∂P, Filter.Tendsto (fun β : PositiveReal => R.uniformError M β 0 J)
      R.zeroTemperatureLimit (𝓝 0) := by
  -- The finite family of Brownian paths has one envelope for all real times.
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  have hf := (polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB).1
  filter_upwards [hf] with M hfin
  obtain ⟨hA, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hfin
  -- Apply the deterministic result on that event, retaining the same environment.
  exact (free_energy_zero_temperature_pathwise_of_deps compact_laplace
    n α M _ hA hb J hJ).2

end PathLaws.StationaryOCY.BF
